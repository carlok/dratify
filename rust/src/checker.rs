// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Carlo Perassi. Licensed under the Apache License 2.0.
//! Native forward DRAT checker: the RUP and RAT rules, at native speed.
//!
//! # Why this exists
//!
//! The Python checker in `dratify/proof.py` is correct and is the reference,
//! but on a large proof it is slow enough to be the dominant cost of verifying
//! a solver's answer, and the ratio grows with proof size. Verification that
//! expensive is verification people switch off with a flag, which defeats the
//! point of shipping a certificate at all. See `bench/` for the current
//! measurements and how to reproduce them.
//!
//! # Why the Python one stays
//!
//! It is not replaced, it is joined. The Python checker remains in the test
//! suite and both must agree on every proof, including the deliberately
//! corrupted ones. That matters more here than anywhere else in the codebase:
//! a checker exists to disagree with a buggy solver, so a checker written by
//! the same author against the same mental model is exactly the thing to be
//! suspicious of. Two implementations that agree, plus proofs from CaDiCaL and
//! kissat that neither implementation authored, is the strongest statement
//! available.
//!
//! # The rules
//!
//! **RUP** (reverse unit propagation): clause `C` is RUP with respect to `F`
//! when assigning every literal of `C` false and propagating yields a conflict.
//! Every clause a CDCL solver learns is RUP by construction.
//!
//! **RAT** (resolution asymmetric tautology): `C` is RAT on its first literal
//! `p` when, for every clause `D` containing `~p`, the resolvent
//! `C ∪ (D \ {~p})` is RUP. RAT clauses need not be entailed -- they only
//! preserve satisfiability -- which is what lets a proof justify
//! blocked-clause addition and extended resolution.
//!
//! Checking is **forward**: every step is verified against the clauses present
//! at that moment. Backward checking (drat-trim's default) is faster because it
//! skips lines that never contribute to the empty clause, but forward checking
//! is what you want when validating your own solver, since it exercises the
//! rarely-taken inferences where bugs live rather than trimming them away.
//!
//! The exception is that a refutation is final. Once unit propagation at the
//! root reaches a conflict, later deletions cannot undo it and every later
//! addition passes, whatever clauses remain. That is sound: every step up to
//! there preserved satisfiability, so a satisfiable input cannot reach it. An
//! input propagation refutes on its own is accepted with the proof unread.

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};

use crate::lrat::Certificate;
use crate::{neg, var_of, Lit};

const U: u8 = 0;
const T: u8 = 1;
const F: u8 = 2;

/// No clause, where a handle is expected.
pub(crate) const NONE: u32 = u32::MAX;

#[derive(Default, Clone, Debug)]
pub struct CheckResult {
    pub ok: bool,
    pub reason: String,
    pub steps: u64,
    pub rup_steps: u64,
    pub rat_steps: u64,
    pub deletions: u64,
    pub ignored_deletions: u64,
    pub resolvents_checked: u64,
    /// 1-based index of the first step that failed, or -1.
    pub failed_step: i64,
    pub failed_clause: Vec<Lit>,
    pub reached_empty: bool,
}

/// A minimal two-watched-literal propagator, separate from the solver's.
///
/// Deliberately plain: no heuristics, no learning, no deletion during
/// propagation. Correctness here is worth more than speed, because it is what
/// everything else is checked against.
pub(crate) struct Prop {
    nvars: u32,
    pub(crate) val: Vec<u8>,
    pub(crate) trail: Vec<Lit>,
    watches: Vec<Vec<u32>>,
    /// Handles of the clauses of one literal.
    units: Vec<u32>,
    clauses: Vec<Option<Vec<Lit>>>,
    // Written here and read only by `Certificate`: no verdict uses them.
    /// Per variable, the clause that set it, or `NONE` if it was assumed.
    pub(crate) reason: Vec<u32>,
    /// The clause the last conflict falsified, or `NONE`.
    pub(crate) conflict: u32,
}

impl Prop {
    fn new(nvars: u32) -> Self {
        Self {
            nvars,
            val: vec![U; 2 * nvars as usize],
            trail: Vec::new(),
            watches: vec![Vec::new(); 2 * nvars as usize],
            units: Vec::new(),
            clauses: Vec::new(),
            reason: vec![NONE; nvars as usize],
            conflict: NONE,
        }
    }

    fn grow(&mut self, nvars: u32) {
        while self.nvars < nvars {
            self.nvars += 1;
            self.val.push(U);
            self.val.push(U);
            self.reason.push(NONE);
            self.watches.push(Vec::new());
            self.watches.push(Vec::new());
        }
    }

    fn attach(&mut self, lits: Vec<Lit>) -> u32 {
        let h = self.clauses.len() as u32;
        if lits.len() >= 2 {
            self.watches[neg(lits[0]) as usize].push(h);
            self.watches[neg(lits[1]) as usize].push(h);
        } else if lits.len() == 1 {
            self.units.push(h);
        }
        self.clauses.push(Some(lits));
        h
    }

    /// The clause of a handle that is in use, as a reason is. `Checker` ignores a
    /// deletion that would take a reason from the root, and above the root nothing
    /// is deleted.
    pub(crate) fn clause(&self, h: u32) -> &[Lit] {
        self.clauses[h as usize].as_deref().expect("a clause in use was deleted")
    }

    fn detach(&mut self, h: u32) {
        let lits = match self.clauses[h as usize].take() {
            None => return,
            Some(l) => l,
        };
        if lits.len() >= 2 {
            for a in [lits[0], lits[1]] {
                let ws = &mut self.watches[neg(a) as usize];
                if let Some(i) = ws.iter().position(|&x| x == h) {
                    // `remove`, not `swap_remove`: the order decides which
                    // conflict is found first, and so what a certificate says.
                    // Python keeps it, and both write the same one.
                    ws.remove(i);
                }
            }
        }
    }

    /// Set `lit` true.  False means that contradicts the trail.
    fn assign(&mut self, lit: Lit, reason: u32) -> bool {
        match self.val[lit as usize] {
            T => true,
            F => false,
            _ => {
                self.val[lit as usize] = T;
                self.val[neg(lit) as usize] = F;
                self.reason[var_of(lit) as usize] = reason;
                self.trail.push(lit);
                true
            }
        }
    }

    fn backtrack(&mut self, size: usize) {
        for i in (size..self.trail.len()).rev() {
            let lit = self.trail[i];
            self.val[lit as usize] = U;
            self.val[neg(lit) as usize] = U;
        }
        self.trail.truncate(size);
    }

    /// Propagate from `qhead`.  True means a conflict was found.
    fn propagate(&mut self, mut qhead: usize) -> bool {
        while qhead < self.trail.len() {
            let p = self.trail[qhead];
            qhead += 1;
            let false_lit = neg(p);
            let mut ws = std::mem::take(&mut self.watches[p as usize]);
            let n = ws.len();
            let (mut i, mut j) = (0usize, 0usize);
            let mut conflict = false;

            while i < n {
                let h = ws[i];
                let lits = match &mut self.clauses[h as usize] {
                    None => {
                        i += 1;
                        continue;
                    }
                    Some(l) => l,
                };
                if lits[0] == false_lit {
                    lits.swap(0, 1);
                }
                let first = lits[0];
                if self.val[first as usize] == T {
                    ws[j] = h;
                    i += 1;
                    j += 1;
                    continue;
                }
                let len = lits.len();
                let mut found = false;
                for k in 2..len {
                    let lk = lits[k];
                    if self.val[lk as usize] != F {
                        lits[1] = lk;
                        lits[k] = false_lit;
                        self.watches[neg(lk) as usize].push(h);
                        found = true;
                        break;
                    }
                }
                if found {
                    i += 1;
                    continue;
                }
                ws[j] = h;
                i += 1;
                j += 1;
                if self.val[first as usize] == F {
                    conflict = true;
                    self.conflict = h;
                    while i < n {
                        ws[j] = ws[i];
                        i += 1;
                        j += 1;
                    }
                    break;
                }
                self.assign(first, h);
            }
            ws.truncate(j);
            self.watches[p as usize] = ws;
            if conflict {
                return true;
            }
        }
        false
    }
}

/// A forward DRAT checker over a fixed input formula.
///
/// # Memory
///
/// The checker keeps per-variable arrays, about 100 bytes per variable, sized
/// to the largest variable it has seen. `new` sizes them from `nvars`, and
/// [`Checker::check_step`] grows them for any larger literal in a step. Nothing
/// bounds that growth: a single step containing a literal near `u32::MAX`
/// asks for around 200 GB, and Rust aborts the process when the allocation
/// fails.
///
/// That is fine for a proof your own solver wrote. If the formula or proof
/// comes from someone else, reject large variable indices before they reach
/// the checker. The `dratify` Python package does this for its callers: it
/// accepts a header of up to 2^20 variables, or more only from a file with at
/// least as many characters as declared variables, accepts proof literals up to
/// 2^20 variables past the formula's, or more only from a proof with as many
/// literal occurrences, and sizes the checker by the variables actually used.
pub struct Checker {
    prop: Prop,
    occ: Vec<Vec<u32>>,
    index: HashMap<Vec<Lit>, Vec<u32>>,
    root_conflict: bool,
    input_refuted: bool,
    check_rat: bool,
    apply_deletions: bool,
    result: CheckResult,
    lrat: Option<Certificate>,
    // What `is_rup` and `is_rat` found, for the certificate and nothing else.
    hints: Vec<u64>,
    candidates: Vec<(u32, Vec<u64>)>,
}

pub(crate) fn key(lits: &[Lit]) -> Vec<Lit> {
    let mut k: Vec<Lit> = lits.to_vec();
    k.sort_unstable();
    k.dedup();
    k
}

/// `lits` without repeated literals, first occurrences kept in order.
/// Borrows when there is nothing to remove, which is almost every step.
pub(crate) fn distinct(lits: &[Lit]) -> Cow<'_, [Lit]> {
    let repeats = if lits.len() <= 16 {
        (1..lits.len()).any(|i| lits[..i].contains(&lits[i]))
    } else {
        let mut seen = HashSet::with_capacity(lits.len());
        !lits.iter().all(|l| seen.insert(*l))
    };
    if !repeats {
        return Cow::Borrowed(lits);
    }
    let mut seen = HashSet::with_capacity(lits.len());
    Cow::Owned(lits.iter().copied().filter(|l| seen.insert(*l)).collect())
}

impl Checker {
    pub fn new(
        nvars: u32,
        clauses: &[Vec<Lit>],
        check_rat: bool,
        apply_deletions: bool,
    ) -> Self {
        let mut c = Self {
            prop: Prop::new(nvars),
            occ: vec![Vec::new(); 2 * nvars as usize],
            index: HashMap::new(),
            root_conflict: false,
            input_refuted: false,
            check_rat,
            apply_deletions,
            result: CheckResult { failed_step: -1, ..Default::default() },
            lrat: None,
            hints: Vec::new(),
            candidates: Vec::new(),
        };
        for cl in clauses {
            // a clause is a set: `(x x)` read as two literals is never unit
            let h = c.insert(distinct(cl).into_owned());
            if cl.is_empty() {
                // the input already contains the empty clause
                c.root_conflict = true;
                c.prop.conflict = h;
            }
        }
        c.root_conflict = c.root_conflict || c.propagate_root();
        c.input_refuted = c.root_conflict;
        c
    }

    /// Like [`Checker::new`], and writes an LRAT certificate of what it accepts,
    /// which a verified checker can check in turn. [`Checker::take_lrat`] has it.
    ///
    /// LRAT names a clause by its place in the DIMACS file, counting from 1. If
    /// `clauses` leaves out some of the file's, as a parser that drops tautologies
    /// does, `left_out` has their places. If it has some without a literal that the
    /// file repeats, `repeats` has theirs. Neither can make a certificate unsound.
    ///
    /// ```
    /// use dratify::Checker;
    /// // (a ∨ b) (a ∨ ¬b) (¬a ∨ b) (¬a ∨ ¬b)
    /// let formula = vec![vec![0, 2], vec![0, 3], vec![1, 2], vec![1, 3]];
    /// let mut c = Checker::with_lrat(2, &formula, true, true, &[], &[]);
    /// assert!(c.check(&[(false, vec![0]), (false, vec![])]).ok);
    /// assert_eq!(c.take_lrat(), "5 1 0 1 2 0\n6 0 5 3 4 0\n");
    /// ```
    pub fn with_lrat(
        nvars: u32,
        clauses: &[Vec<Lit>],
        check_rat: bool,
        apply_deletions: bool,
        left_out: &[u64],
        repeats: &[u64],
    ) -> Self {
        let mut c = Self::new(nvars, clauses, check_rat, apply_deletions);
        let mut lrat = Certificate::new(clauses, left_out, repeats);
        lrat.root(&c.prop, c.root_conflict);
        c.lrat = Some(lrat);
        c
    }

    /// The certificate written since the last call, so a long one can be moved out
    /// between steps. It refutes the formula once the empty clause was accepted, by
    /// [`Checker::check`] or [`Checker::check_step`]. Empty without
    /// [`Checker::with_lrat`].
    pub fn take_lrat(&mut self) -> String {
        self.lrat.as_mut().map(Certificate::take).unwrap_or_default()
    }

    fn grow(&mut self, lits: &[Lit]) {
        let need = lits.iter().map(|&l| var_of(l) + 1).max().unwrap_or(0);
        if need > self.prop.nvars {
            self.prop.grow(need);
            while self.occ.len() < 2 * self.prop.nvars as usize {
                self.occ.push(Vec::new());
            }
        }
    }

    fn insert(&mut self, lits: Vec<Lit>) -> u32 {
        self.grow(&lits);
        let k = key(&lits);
        let h = self.prop.attach(lits.clone());
        self.index.entry(k).or_default().push(h);
        for &l in &lits {
            self.occ[l as usize].push(h);
        }
        h
    }

    fn erase(&mut self, lits: &[Lit]) -> bool {
        let k = key(lits);
        let h = match self.index.get_mut(&k) {
            None => return false,
            Some(v) => match v.pop() {
                None => return false,
                Some(h) => h,
            },
        };
        let stored = self.prop.clauses[h as usize].clone();
        self.prop.detach(h);
        if let Some(lrat) = &mut self.lrat {
            lrat.deleted(h);
        }
        if let Some(st) = stored {
            for l in st {
                let o = &mut self.occ[l as usize];
                if let Some(i) = o.iter().position(|&x| x == h) {
                    // `remove`, not `swap_remove`: the order of this list is
                    // the order RAT tries resolvents in, and it stops at the
                    // first that fails. The Python checker preserves order, so
                    // swapping made `resolvents_checked` differ between the two
                    // after a deletion -- same verdict, different count. The
                    // fuzzer found it at round 6,631 of seed 1.
                    o.remove(i);
                }
            }
        }
        true
    }

    fn propagate_root(&mut self) -> bool {
        let units = self.prop.units.clone();
        for h in units {
            let u = self.prop.clause(h)[0];
            if !self.prop.assign(u, h) {
                self.prop.conflict = h;
                return true;
            }
        }
        self.prop.propagate(0)
    }

    /// True when negating `lits` and propagating yields a conflict.
    fn is_rup(&mut self, lits: &[Lit]) -> bool {
        if self.root_conflict {
            return true; // a refutation is final: see the module docs
        }
        let mark = self.prop.trail.len();
        let mut conflict = false;
        for &l in lits {
            if self.prop.val[l as usize] == T {
                // already satisfied at root: negating it is immediately
                // inconsistent, so RUP holds trivially
                conflict = true;
                self.prop.conflict = NONE;
                break;
            }
            if !self.prop.assign(neg(l), NONE) {
                conflict = true;
                break;
            }
        }
        if !conflict {
            conflict = self.prop.propagate(mark);
        }
        if conflict {
            if let Some(lrat) = &mut self.lrat {
                self.hints = lrat.hints(&self.prop, lits, mark);
            }
        }
        self.prop.backtrack(mark);
        conflict
    }

    /// Exactly one literal true at the root and all the others false.
    ///
    /// Every reason clause looks like this, so a deletion that passes this test
    /// is ignored: the root assignment is never undone, and erasing the clause
    /// would leave a root literal resting on nothing. Testing only the length
    /// let a satisfiable formula be refuted, through a RAT step that no longer
    /// saw the reason. This is drat-trim's operational reading of deletion
    /// (Rebola-Pardo and Biere, 2018), approximated by the root-unit test, and
    /// ignoring a deletion is always sound: it only leaves more clauses to
    /// satisfy. Not asked once the root has conflicted. Propagation stopped
    /// part way there, at a point that depends on watch order, so the answer
    /// would too, and by then nothing a deletion does can matter.
    fn unit_at_root(&self, lits: &[Lit]) -> bool {
        let mut true_lits = 0;
        for &l in lits {
            match self.prop.val[l as usize] {
                U => return false,
                T => true_lits += 1,
                _ => {}
            }
        }
        true_lits == 1
    }

    /// RAT on the first literal, the pivot convention DRAT mandates.
    fn is_rat(&mut self, lits: &[Lit]) -> bool {
        self.candidates.clear();
        if lits.is_empty() {
            return false;
        }
        let pivot = lits[0];
        let n = neg(pivot);
        if n as usize >= self.occ.len() {
            return true; // nothing contains ~pivot: vacuously RAT
        }
        let clause_set: std::collections::HashSet<Lit> = lits.iter().copied().collect();
        for h in self.occ[n as usize].clone() {
            let d = match &self.prop.clauses[h as usize] {
                None => continue,
                Some(d) => d.clone(),
            };
            let mut resolvent: Vec<Lit> = lits.to_vec();
            let mut tautology = false;
            for &l in &d {
                if l == n {
                    continue;
                }
                if clause_set.contains(&neg(l)) {
                    tautology = true;
                    break;
                }
                if !clause_set.contains(&l) {
                    resolvent.push(l);
                }
            }
            if tautology {
                if self.lrat.is_some() {
                    self.candidates.push((h, Vec::new()));
                }
                continue;
            }
            self.result.resolvents_checked += 1;
            if !self.is_rup(&resolvent) {
                return false;
            }
            if self.lrat.is_some() {
                self.candidates.push((h, std::mem::take(&mut self.hints)));
            }
        }
        true
    }

    pub fn check_step(&mut self, is_deletion: bool, lits: &[Lit]) -> bool {
        self.result.steps += 1;
        // A clause is a set: `1 1 0` is the clause (1). Everything below
        // counted occurrences, so a repeated literal made a unit lemma look
        // like two free literals -- it never became unit at the root, and a
        // valid proof was rejected -- and `d 1 1 0` slipped past the length test
        // for deletions. Removing repeats here covers RUP, RAT,
        // storage and deletion at once; keeping the first occurrence keeps the
        // RAT pivot. The Python checker does the same in the same place. A
        // rejected step is still reported as the proof wrote it.
        let written = lits;
        let lits = distinct(lits);
        let lits: &[Lit] = &lits;
        if !lits.is_empty() {
            // a proof may introduce variables the formula never mentions --
            // that is exactly what an extended-resolution step does
            self.grow(lits);
        }
        if is_deletion {
            if lits.len() <= 1 {
                // A clause of at most one literal is never deleted. See
                // `unit_at_root` for the longer ones.
                self.result.ignored_deletions += 1;
                return true;
            }
            if self.apply_deletions {
                if !self.root_conflict && !self.unit_at_root(lits) && self.erase(lits) {
                    self.result.deletions += 1;
                } else {
                    self.result.ignored_deletions += 1;
                }
            }
            return true;
        }

        // After the conflict the certificate takes the empty clause and no other.
        let open = !self.root_conflict;
        if self.is_rup(lits) {
            self.result.rup_steps += 1;
            if let (true, Some(lrat)) = (open, &mut self.lrat) {
                lrat.lemma(lits, &self.hints, &[]);
            }
        } else if self.check_rat && self.is_rat(lits) {
            self.result.rat_steps += 1;
            if let Some(lrat) = &mut self.lrat {
                lrat.lemma(lits, &[], &self.candidates);
            }
        } else {
            self.result.failed_step = self.result.steps as i64;
            self.result.failed_clause = written.to_vec();
            self.result.reason = if self.check_rat {
                "clause is neither RUP nor RAT with respect to the clauses \
                 available at this point"
                    .to_string()
            } else {
                "clause is not RUP (RAT checking disabled)".to_string()
            };
            return false;
        }

        if lits.is_empty() {
            self.result.reached_empty = true;
            if let Some(lrat) = &mut self.lrat {
                lrat.seal();
            }
            return true;
        }
        self.add_lemma(lits);
        if let (true, Some(lrat)) = (open, &mut self.lrat) {
            lrat.root(&self.prop, self.root_conflict);
        }
        true
    }

    /// Store a verified lemma and bring the root assignment up to date.
    ///
    /// The root assignment is propagated once and never revisited, so a new
    /// clause has to be reconciled with it on arrival. Attaching it watching
    /// its first two literals regardless of their values -- as this did, and
    /// as the Python checker did -- loses a lemma that is already unit at the
    /// root: its last literal should become true there and propagate, and
    /// nothing made it so. Later lemmas that depended on it were rejected.
    /// The two implementations shared the mistake, so comparing them could
    /// not find it; a CaDiCaL proof that drat-trim verifies did.
    ///
    /// Watch literals that are not false; if at most one is, the clause is
    /// unit (or falsified) at the root, so act on it now. Only the stored
    /// copy is reordered: the step's own order fixed the RAT pivot already.
    fn add_lemma(&mut self, lits: &[Lit]) {
        if lits.iter().any(|&l| self.prop.val[l as usize] == T) {
            self.insert(lits.to_vec()); // satisfied at the root: inert
            return;
        }
        let mut stored: Vec<Lit> = lits
            .iter()
            .copied()
            .filter(|&l| self.prop.val[l as usize] != F)
            .collect();
        let free = stored.len();
        let first_free = stored.first().copied();
        stored.extend(lits.iter().copied().filter(|&l| self.prop.val[l as usize] == F));
        let h = self.insert(stored);
        if free >= 2 {
            return;
        }
        match first_free {
            None => self.root_conflict = true, // falsified at the root
            Some(l) => {
                if !self.prop.assign(l, h) {
                    self.root_conflict = true;
                } else {
                    let from = self.prop.trail.len() - 1;
                    if self.prop.propagate(from) {
                        self.root_conflict = true;
                    }
                }
            }
        }
    }

    /// Read `steps` and conclude, on a checker that may already be in use.
    ///
    /// This tested `root_conflict` on entry, which a verified lemma also sets,
    /// so a second call claimed the input was refuted and reported an empty
    /// clause nobody derived. Only the input being refuted skips the proof, and
    /// a proof that is already over, one way or the other, is not read further.
    pub fn check(&mut self, steps: &[(bool, Vec<Lit>)]) -> CheckResult {
        if self.input_refuted {
            self.result.ok = true;
            self.result.reached_empty = true;
            self.result.reason =
                "input formula is refuted by unit propagation alone".to_string();
            if let Some(lrat) = &mut self.lrat {
                lrat.seal();
            }
            return self.result.clone();
        }
        if self.result.failed_step != -1 {
            self.result.ok = false;
            return self.result.clone();
        }
        if !self.result.reached_empty {
            for (is_del, lits) in steps {
                if !self.check_step(*is_del, lits) {
                    self.result.ok = false;
                    return self.result.clone();
                }
                if self.result.reached_empty {
                    break;
                }
            }
        }
        if self.result.reached_empty {
            self.result.ok = true;
            self.result.reason = "empty clause derived and every step verified".to_string();
        } else {
            self.result.ok = false;
            self.result.reason =
                "every step verified, but the proof never derives the empty clause"
                    .to_string();
        }
        self.result.clone()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// DIMACS literal to internal: variable |d|-1, negated when d < 0.
    fn d(x: i32) -> Lit {
        (2 * (x.unsigned_abs() - 1) + u32::from(x < 0)) as Lit
    }

    /// 1 and 2 are false at the root; (1 2 3) is RUP and, once added, makes 3
    /// true at the root, which yields 5 and then 6. Without it 6 is not RUP,
    /// and (-6 7) stops 6 being accepted vacuously as RAT. Both checkers used
    /// to reject the 6: the lemma was attached without reconciling it with
    /// the root assignment. See tests/test_root_units.py on the Python side.
    fn unit_at_root_formula(refutable: bool) -> Vec<Vec<Lit>> {
        let mut f: Vec<Vec<Lit>> = [
            vec![-1], vec![-2], vec![1, 2, 3, 4], vec![1, 2, 3, -4],
            vec![-3, 5], vec![-3, -5, 6], vec![-6, 7],
        ]
        .iter()
        .map(|c| c.iter().map(|&x| d(x)).collect())
        .collect();
        if refutable {
            f.push(vec![d(-7)]);
        }
        f
    }

    #[test]
    fn a_lemma_unit_at_the_root_extends_the_root_assignment() {
        for order in [[1, 2, 3], [2, 1, 3], [3, 1, 2], [1, 3, 2], [3, 2, 1]] {
            let lemma: Vec<Lit> = order.iter().map(|&x| d(x)).collect();
            let steps = vec![(false, lemma), (false, vec![d(6)])];
            let r = Checker::new(7, &unit_at_root_formula(false), true, true).check(&steps);
            assert_eq!(r.failed_step, -1, "order {order:?}: {}", r.reason);
            assert_eq!(r.rup_steps, 2, "order {order:?}: 6 must be RUP");
        }
    }

    #[test]
    fn and_the_refutation_built_on_it_goes_through() {
        let steps = vec![
            (false, vec![d(1), d(2), d(3)]),
            (false, vec![d(6)]),
            (false, vec![]),
        ];
        let r = Checker::new(7, &unit_at_root_formula(true), true, true).check(&steps);
        assert!(r.ok, "{}", r.reason);
    }

    #[test]
    fn without_the_unit_at_root_lemma_six_is_still_rejected() {
        let r = Checker::new(7, &unit_at_root_formula(false), true, true)
            .check(&[(false, vec![d(6)])]);
        assert_eq!(r.failed_step, 1);
    }

    #[test]
    fn refutes_a_formula_already_containing_the_empty_clause() {
        let r = Checker::new(2, &[vec![]], true, true).check(&[]);
        assert!(r.ok);
    }

    #[test]
    fn contradictory_units_are_refuted_by_propagation() {
        let r = Checker::new(1, &[vec![0], vec![1]], true, true).check(&[]);
        assert!(r.ok);
        assert!(r.reason.contains("unit propagation"));
    }

    #[test]
    fn a_repeat_in_the_input_is_the_same_clause() {
        let r = Checker::new(1, &[vec![0, 0], vec![1, 1]], true, true).check(&[]);
        assert!(r.ok, "{}", r.reason);
    }

    #[test]
    fn a_valid_rup_chain_verifies() {
        // (a v b) (~a v b) (a v ~b) (~a v ~b) is unsatisfiable
        let f = vec![vec![0, 2], vec![1, 2], vec![0, 3], vec![1, 3]];
        let steps = vec![(false, vec![2]), (false, vec![3]), (false, vec![])];
        let r = Checker::new(2, &f, true, true).check(&steps);
        assert!(r.ok, "{}", r.reason);
        assert!(r.reached_empty);
    }

    #[test]
    fn claiming_the_empty_clause_on_a_satisfiable_formula_is_rejected() {
        let f = vec![vec![0, 2]];
        let r = Checker::new(2, &f, true, true).check(&[(false, vec![])]);
        assert!(!r.ok);
        assert_eq!(r.failed_step, 1);
    }

    #[test]
    fn rat_accepts_what_rup_rejects() {
        // F = { ~a v b }.  (a v ~b) is not RUP but is RAT on a: the only clause
        // containing ~a is (~a v b), and the resolvent is a tautology.
        let f = vec![vec![1, 2]];
        let clause = vec![0u32, 3];

        let mut rup_only = Checker::new(2, &f, false, true);
        assert!(!rup_only.check_step(false, &clause));

        let mut with_rat = Checker::new(2, &f, true, true);
        assert!(with_rat.check_step(false, &clause));
        assert_eq!(with_rat.result.rat_steps, 1);
    }

    /// (1 2) (1 -2) (-1 3) (-1 -3): refuted by `1 0` and then `0`.
    fn needs_unit_one() -> Vec<Vec<Lit>> {
        [vec![1, 2], vec![1, -2], vec![-1, 3], vec![-1, -3]]
            .iter()
            .map(|c| c.iter().map(|&x| d(x)).collect())
            .collect()
    }

    #[test]
    fn a_repeated_literal_is_the_same_clause() {
        // `1 1 0` is the clause (1). Counted by occurrence it had two free
        // literals, never became unit at the root, and `0` was rejected.
        for lemma in [vec![d(1)], vec![d(1), d(1)], vec![d(1), d(1), d(1)]] {
            let steps = vec![(false, lemma.clone()), (false, vec![])];
            let r = Checker::new(3, &needs_unit_one(), true, true).check(&steps);
            assert!(r.ok, "{lemma:?}: {}", r.reason);
        }
    }

    #[test]
    fn a_repeated_literal_does_not_make_a_unit_deletable() {
        let f: Vec<Vec<Lit>> = vec![vec![d(1)], vec![d(-1), d(2)]];
        for del in [vec![d(1)], vec![d(1), d(1)]] {
            let r = Checker::new(2, &f, true, true).check(&[(true, del.clone())]);
            assert_eq!((r.deletions, r.ignored_deletions), (0, 1), "{del:?}");
        }
    }

    /// (1) (-1 2), satisfied by making both true. `d -1 2` used to erase the
    /// reason for 2 and leave 2 true, so (-2) passed as vacuously RAT, was found
    /// false at the root, and the empty clause passed on the conflict.
    #[test]
    fn a_reason_clause_is_not_deleted() {
        let f: Vec<Vec<Lit>> = vec![vec![d(1)], vec![d(-1), d(2)]];
        let steps = vec![
            (true, vec![d(-1), d(2)]),
            (false, vec![d(-2)]),
            (false, vec![]),
        ];
        let r = Checker::new(2, &f, true, true).check(&steps);
        assert!(!r.ok, "this formula is satisfiable");
        assert_eq!(r.failed_step, 2);
        assert_eq!((r.deletions, r.ignored_deletions), (0, 1));
    }

    #[test]
    fn only_a_clause_unit_at_the_root_is_kept() {
        // 1 is true and 2 unassigned, so (1 2) is not unit at the root
        let f: Vec<Vec<Lit>> = vec![vec![d(1)], vec![d(1), d(2)]];
        let r = Checker::new(2, &f, true, true).check(&[(true, vec![d(1), d(2)])]);
        assert_eq!((r.deletions, r.ignored_deletions), (1, 0));
    }

    #[test]
    fn a_rejected_step_is_reported_as_written() {
        let r = Checker::new(2, &[vec![d(-1), d(2)]], true, true)
            .check(&[(false, vec![d(1), d(1)])]);
        assert_eq!(r.failed_step, 1);
        assert_eq!(r.failed_clause, vec![d(1), d(1)]);
    }

    /// (1 2) (1 -2) (-1 2) (-1 -2), which the single lemma (1) refutes at the root.
    fn square() -> Vec<Vec<Lit>> {
        vec![vec![0, 2], vec![0, 3], vec![1, 2], vec![1, 3]]
    }

    #[test]
    fn a_used_checker_does_not_report_an_empty_clause_nobody_derived() {
        let whole = Checker::new(2, &square(), true, true).check(&[(false, vec![0])]);
        assert!(!whole.reached_empty);
        let mut c = Checker::new(2, &square(), true, true);
        assert!(c.check_step(false, &[0]));
        let after = c.check(&[]);
        assert!(!after.ok && !after.reached_empty, "{}", after.reason);
        assert_eq!(after.reason, whole.reason);
    }

    #[test]
    fn a_proof_in_two_pieces_reads_the_second() {
        let mut c = Checker::new(2, &square(), true, true);
        c.check(&[(false, vec![0])]);
        let r = c.check(&[(false, vec![2]), (false, vec![])]);
        assert!(r.ok, "{}", r.reason);
        assert_eq!((r.steps, r.rup_steps), (3, 3));
        assert_eq!(r.reason, "empty clause derived and every step verified");
        assert_eq!(c.check(&[(false, vec![2])]).steps, 3, "it is over");
    }

    #[test]
    fn a_rejected_step_keeps_its_reason() {
        let f = vec![vec![1, 2]];
        let mut c = Checker::new(2, &f, false, true);
        assert!(!c.check_step(false, &[0, 3]));
        let r = c.check(&[(false, vec![])]);
        assert_eq!(r.failed_step, 1);
        assert_eq!(r.steps, 1);
        assert_eq!(r.reason, "clause is not RUP (RAT checking disabled)");
    }

    #[test]
    fn distinct_keeps_first_occurrences_in_order() {
        assert!(matches!(distinct(&[4, 2, 6]), Cow::Borrowed(_)));
        assert_eq!(&*distinct(&[4, 2, 4, 6, 2]), &[4, 2, 6]);
        // the long-clause path
        let long: Vec<Lit> = (0..20).chain([3, 19]).collect();
        assert_eq!(&*distinct(&long), &(0..20).collect::<Vec<Lit>>()[..]);
    }

    #[test]
    fn proof_introducing_a_fresh_variable_does_not_panic() {
        // extended resolution: define d <-> (a & b) on a variable the formula
        // never mentions
        let f = vec![vec![0, 2]];
        let mut c = Checker::new(2, &f, true, true);
        for clause in [vec![5u32, 0], vec![5, 2], vec![4, 1, 3]] {
            assert!(c.check_step(false, &clause), "rejected {clause:?}");
        }
    }
}
