// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Carlo Perassi. Licensed under the Apache License 2.0.
//! LRAT certificates, written from what the checker finds.
//!
//! The same design as `src/dratify/lrat.py`, which describes the format and says
//! what a certificate holds that the proof does not. In short: a literal that
//! becomes true at the root gets a clause of its own, which later hints name;
//! input tautologies are deleted at the start and those of the proof left out; an
//! input clause that repeats a literal is replaced by one that does not; and after
//! the conflict nothing is added but the empty clause.

use std::collections::BTreeSet;
use std::fmt::Write;

use crate::checker::{distinct, key, Prop, NONE};
use crate::{neg, var_of, Lit};

/// The LRAT side of a `Checker`: it watches and writes, and decides nothing.
pub(crate) struct Certificate {
    out: String,
    /// Number of each clause the propagator holds, by handle, or 0 if left out.
    ids: Vec<u64>,
    /// For a literal true at the root, the number of the clause that is only that
    /// literal. 0 for the others.
    unit: Vec<u64>,
    /// How much of the trail `unit` covers.
    rooted: usize,
    last: u64,
    /// Hints for the empty clause, from the root conflict until they are written.
    ending: Option<Vec<u64>>,
    /// By literal, all false between calls to `hints`.
    seen: Vec<bool>,
}

fn is_tautology(lits: &[Lit]) -> bool {
    key(lits).windows(2).any(|w| w[1] == neg(w[0]))
}

impl Certificate {
    /// `left_out` has the places of the file's clauses that are not in `clauses`,
    /// and `repeats` of those that are there without a literal they repeat.
    pub(crate) fn new(clauses: &[Vec<Lit>], left_out: &[u64], repeats: &[u64]) -> Self {
        let mut void: BTreeSet<u64> = left_out.iter().copied().collect();
        let repeats: BTreeSet<u64> = repeats.iter().copied().collect();
        let mut c = Self {
            out: String::new(),
            ids: Vec::with_capacity(clauses.len()),
            unit: Vec::new(),
            rooted: 0,
            last: (clauses.len() + void.len()) as u64,
            ending: None,
            seen: Vec::new(),
        };
        let mut n = 0;
        for clause in clauses {
            n += 1;
            while void.contains(&n) {
                n += 1;
            }
            let once = distinct(clause);
            let id = if is_tautology(clause) {
                0
            } else if once.len() < clause.len() || repeats.contains(&n) {
                c.add(&once, std::iter::once(n as i64))
            } else {
                n
            };
            if id != n {
                void.insert(n);
            }
            c.ids.push(id);
        }
        if !void.is_empty() {
            c.delete(void);
        }
        c
    }

    // -- lines ------------------------------------------------------------

    fn add(&mut self, lits: &[Lit], hints: impl Iterator<Item = i64>) -> u64 {
        self.last += 1;
        self.put(self.last);
        for &l in lits {
            self.out.push_str(if l & 1 == 1 { "-" } else { "" });
            self.put(var_of(l) as u64 + 1);
        }
        self.out.push_str("0 ");
        for h in hints {
            self.put(h);
        }
        self.out.push_str("0\n");
        self.last
    }

    fn put(&mut self, number: impl std::fmt::Display) {
        write!(self.out, "{number} ").expect("a String takes everything");
    }

    fn delete(&mut self, ids: impl IntoIterator<Item = u64>) {
        self.put(self.last);
        self.out.push_str("d ");
        for n in ids {
            self.put(n);
        }
        self.out.push_str("0\n");
    }

    pub(crate) fn take(&mut self) -> String {
        std::mem::take(&mut self.out)
    }

    // -- what the checker tells -------------------------------------------

    fn unit(&self, l: Lit) -> u64 {
        self.unit.get(l as usize).copied().unwrap_or(0)
    }

    /// Why taking every literal of `lits` false ends in a conflict.
    ///
    /// Asked while the conflict stands. `mark` is where the trail was before the
    /// assumptions, so what lies below it is true at the root.
    pub(crate) fn hints(&mut self, prop: &Prop, lits: &[Lit], mark: usize) -> Vec<u64> {
        if prop.conflict == NONE {
            // one of `lits` is true at the root
            return lits.iter().map(|&l| self.unit(l)).find(|&n| n != 0).into_iter().collect();
        }
        self.seen.resize(prop.val.len(), false);
        let mut used = vec![prop.conflict];
        let mut need: Vec<Lit> = Vec::new();
        self.mark(prop.clause(prop.conflict), &mut need);
        for &t in prop.trail[mark..].iter().rev() {
            let h = prop.reason[var_of(t) as usize];
            if h != NONE && self.seen[neg(t) as usize] {
                used.push(h);
                self.mark(prop.clause(h), &mut need);
            }
        }
        for &l in lits {
            self.seen[l as usize] = false;
        }
        let mut hints = Vec::new();
        for l in need {
            if std::mem::take(&mut self.seen[l as usize]) && self.unit(neg(l)) != 0 {
                hints.push(self.unit(neg(l)));
            }
        }
        hints.sort_unstable();
        hints.extend(used.iter().rev().map(|&h| self.ids[h as usize]));
        hints
    }

    fn mark(&mut self, clause: &[Lit], need: &mut Vec<Lit>) {
        for &l in clause {
            if !std::mem::replace(&mut self.seen[l as usize], true) {
                need.push(l);
            }
        }
    }

    /// A step was accepted, and its clause is the next the propagator stores.
    pub(crate) fn lemma(&mut self, lits: &[Lit], hints: &[u64], candidates: &[(u32, Vec<u64>)]) {
        if is_tautology(lits) {
            self.ids.push(0);
            return;
        }
        let mut line: Vec<i64> = hints.iter().map(|&n| n as i64).collect();
        let mut named: Vec<(u64, &[u64])> =
            candidates.iter().map(|(h, why)| (self.ids[*h as usize], &why[..])).collect();
        named.sort_unstable();
        for (n, why) in named.into_iter().filter(|c| c.0 != 0) {
            line.push(-(n as i64));
            line.extend(why.iter().map(|&n| n as i64));
        }
        let n = self.add(lits, line.into_iter());
        self.ids.push(n);
    }

    /// The root assignment was brought up to date.
    ///
    /// Every literal newly true there gets a clause of its own. If it ended in a
    /// conflict, only the empty clause is left to prove, and its hints are worked
    /// out now: the checker goes on storing lemmas, which can replace what the
    /// propagator says about the conflict.
    pub(crate) fn root(&mut self, prop: &Prop, conflict: bool) {
        if conflict {
            self.ending = Some(self.hints(prop, &[], self.rooted));
            return;
        }
        self.unit.resize(prop.val.len(), 0);
        for &t in &prop.trail[self.rooted..] {
            let h = prop.reason[var_of(t) as usize];
            let clause = prop.clause(h);
            self.unit[t as usize] = if clause.len() == 1 {
                self.ids[h as usize]
            } else {
                let mut why: Vec<i64> = clause
                    .iter()
                    .filter(|&&l| l != t)
                    .map(|&l| self.unit(neg(l)) as i64)
                    .collect();
                why.push(self.ids[h as usize] as i64);
                self.add(&[t], why.into_iter())
            };
        }
        self.rooted = prop.trail.len();
    }

    pub(crate) fn deleted(&mut self, h: u32) {
        let n = self.ids[h as usize];
        if n != 0 {
            self.delete([n]);
        }
    }

    /// The proof is accepted: add the empty clause, once.
    pub(crate) fn seal(&mut self) {
        if let Some(hints) = self.ending.take() {
            self.add(&[], hints.into_iter().map(|n| n as i64));
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::{Checker, Lit};

    /// Name, formula, proof and certificate, with ` / ` between lines.
    ///
    /// The Python checker writes these texts too, and `tests/lrat_reference.py`
    /// accepted each. The two engines may pick different clauses after a deletion,
    /// so the cases with one are small enough to leave no choice.
    const CASES: &[(&str, &str, &str, &str)] = &[
        ("a contradiction in the input",
         "1 0 -1 0",
         "0",
         "3 0 1 2 0"),
        ("an empty clause in the input",
         "1 0 0",
         "0",
         "3 0 2 0"),
        ("a chain of units in the input",
         "1 0 -1 2 0 -2 3 0 -3 -1 4 0 -4 -2 0",
         "0",
         "6 0 1 2 3 5 4 0"),
        ("a RAT step with a satisfied candidate",
         "1 2 0",
         "-1 -2 0",
         "2 -1 -2 0 -1 0"),
        ("a RAT step without candidates",
         "1 2 0",
         "3 1 0",
         "2 3 1 0 0"),
        ("a RAT step whose candidate needs hints",
         "1 2 0 2 3 4 0 2 3 -4 0",
         "-1 3 0",
         "4 -1 3 0 -1 2 3 0"),
        ("a RAT step after a deletion",
         "1 2 0 1 3 0",
         "d 1 2 0 -1 -3 0",
         "2 d 1 0 / 3 -1 -3 0 -2 0"),
        ("a definition",
         "1 2 0",
         "3 -1 -2 0 -3 1 0 -3 2 0",
         "2 3 -1 -2 0 0 / 3 -3 1 0 -2 0 / 4 -3 2 0 -2 0"),
        ("a refutation",
         "1 2 0 1 -2 0 -1 2 0 -1 -2 0",
         "1 0 0",
         "5 1 0 1 2 0 / 6 0 5 3 4 0"),
        ("hints in the order they are needed",
         "-4 5 0 -4 -5 0 -2 -3 4 0 -2 3 0 1 2 0 -1 2 0",
         "2 0 0",
         "7 2 0 5 6 0 / 8 0 7 4 3 1 2 0"),
        ("a lemma true at the root",
         "1 0 -1 2 0",
         "3 2 0",
         "3 2 0 1 2 0 / 4 3 2 0 3 0"),
        ("a lemma unit at the root",
         "-1 0 -2 0 1 2 3 4 0 1 2 3 -4 0 -3 5 0 -3 -5 6 0 -6 7 0",
         "1 2 3 0 6 0 7 4 0",
         "8 1 2 3 0 3 4 0 / 9 3 0 1 2 8 0 / 10 5 0 9 5 0 / 11 6 0 10 9 6 0 / 12 7 0 11 7 0 / 13 6 0 11 0 / 14 7 4 0 12 0"),
        ("a deletion",
         "1 2 0 1 -2 0 -1 2 0 -1 -2 0",
         "d 2 -1 0",
         "4 d 3 0"),
        ("a deleted lemma",
         "1 2 0 1 -2 0 -1 2 0 -1 -2 0",
         "1 2 3 0 d 3 2 1 0 1 0 0",
         "5 1 2 3 0 1 0 / 5 d 5 0 / 6 1 0 1 2 0 / 7 0 6 3 4 0"),
        ("one of two equal clauses deleted",
         "1 2 0 1 -2 0 -1 2 0 -1 -2 0 2 1 0",
         "d 1 2 0 1 0 0",
         "5 d 5 0 / 6 1 0 1 2 0 / 7 0 6 3 4 0"),
        ("deletions that are ignored",
         "1 0 -1 2 0",
         "d -1 2 0 d 2 3 0 d 1 0",
         "3 2 0 1 2 0"),
        ("a repeated literal",
         "1 2 0 1 -2 0 -1 2 0 -1 -2 0",
         "1 1 0 0",
         "5 1 0 1 2 0 / 6 0 5 3 4 0"),
        ("steps after the conflict",
         "1 2 0 1 -2 0 -1 2 0 -1 -2 0",
         "1 0 -1 0 -7 0 d 1 2 0 -2 -1 0 0",
         "5 1 0 1 2 0 / 6 0 5 3 4 0"),
        ("a tautology in the input",
         "1 2 0 2 3 -2 0 1 -2 0 -1 2 0 -1 -2 0",
         "1 0 0",
         "5 d 2 0 / 6 1 0 1 3 0 / 7 0 6 4 5 0"),
        ("a tautology first and last",
         "3 -3 0 1 2 0 1 -2 0 -1 2 0 -1 -2 0 1 -1 0",
         "1 0 0",
         "6 d 1 6 0 / 7 1 0 2 3 0 / 8 0 7 4 5 0"),
        ("a unit clause that repeats its literal",
         "1 1 0 -1 0",
         "0",
         "3 1 0 1 0 / 3 d 1 0 / 4 0 3 2 0"),
        ("repeated literals among tautologies",
         "1 -1 0 2 1 2 0 1 -2 0 -1 2 0 -2 -1 -1 -2 0 2 2 -2 0",
         "1 0 0",
         "7 2 1 0 2 0 / 8 -2 -1 0 5 0 / 8 d 1 2 5 6 0 / 9 1 0 7 3 0 / 10 0 9 4 8 0"),
        ("a repeated literal among the candidates",
         "1 2 1 0 1 3 0",
         "-1 -2 -3 0",
         "3 1 2 0 1 0 / 3 d 1 0 / 4 -1 -2 -3 0 -2 -3 0"),
        ("a tautology in the proof",
         "1 2 0 1 -2 0 -1 2 0 -1 -2 0",
         "3 -3 0 1 0 0",
         "5 1 0 1 2 0 / 6 0 5 3 4 0"),
        ("a tautology among the candidates",
         "1 2 0",
         "3 -3 1 0 -1 -2 0",
         "2 -1 -2 0 -1 0"),
        ("a deleted tautology",
         "1 2 0 1 -2 0 -1 2 0 -1 -2 0",
         "3 -3 1 0 d 1 3 -3 0 1 0 0",
         "5 1 0 1 2 0 / 6 0 5 3 4 0"),
        ("a step that needs facts from the root",
         "1 0 2 0 -2 -1 3 4 0 -2 -1 3 -4 0",
         "3 0",
         "5 3 0 1 2 3 4 0"),
        ("a conflict that rests on the root",
         "1 0 -1 2 0 -2 3 4 0 -2 3 -4 0 -2 -3 4 0 -2 -3 -4 0",
         "3 0 0",
         "7 2 0 1 2 0 / 8 3 0 7 3 4 0 / 9 0 7 8 5 6 0"),
        ("a RAT step after a RUP step",
         "1 2 0 1 -2 0",
         "1 3 0 4 5 0",
         "3 1 3 0 1 2 0 / 4 4 5 0 0"),
        ("the order of the clauses after a deletion",
         "-2 1 0 3 1 0 1 -3 0",
         "d -2 1 0 1 0",
         "3 d 1 0 / 4 1 0 2 3 0"),
        ("a proof that stops short",
         "1 2 0 1 -2 0 -1 2 0 -1 -2 0",
         "1 2 3 0",
         "5 1 2 3 0 1 0"),
        ("a step that fails",
         "1 2 0 -1 2 0",
         "1 2 3 0 -2 0 0",
         "3 1 2 3 0 1 0"),
    ];

    fn clauses(text: &str) -> Vec<Vec<i64>> {
        let mut out = vec![vec![]];
        for d in text.split_whitespace().filter_map(|t| t.parse::<i64>().ok()) {
            match d {
                0 => out.push(vec![]),
                _ => out.last_mut().unwrap().push(d),
            }
        }
        assert!(out.pop().unwrap().is_empty(), "no 0 at the end of {text:?}");
        out
    }

    fn lits(clause: &[i64]) -> Vec<Lit> {
        clause.iter().map(|d| (d.unsigned_abs() as u32 - 1) * 2 + u32::from(*d < 0)).collect()
    }

    fn steps(text: &str) -> Vec<(bool, Vec<Lit>)> {
        let mut deletion = vec![];
        for part in text.split_inclusive(" 0") {
            deletion.push(part.trim_start().starts_with('d'));
        }
        let written = clauses(text);
        assert_eq!(deletion.len(), written.len(), "{text:?}");
        deletion.into_iter().zip(written.iter().map(|c| lits(c))).collect()
    }

    fn nvars(cnf: &str) -> u32 {
        clauses(cnf).iter().flatten().map(|d| d.unsigned_abs() as u32).max().unwrap_or(0)
    }

    /// A checker for `cnf` read as `parse_dimacs` does: without the tautologies, and
    /// without a second occurrence of a literal.
    fn checker(cnf: &str, apply_deletions: bool) -> Checker {
        let (mut kept, mut left_out, mut repeats) = (vec![], vec![], vec![]);
        for (clause, place) in clauses(cnf).iter().zip(1..) {
            let mut once = clause.clone();
            let mut seen = std::collections::HashSet::new();
            once.retain(|d| seen.insert(*d));
            if once.iter().any(|d| once.contains(&-d)) {
                left_out.push(place);
                continue;
            }
            if once.len() < clause.len() {
                repeats.push(place);
            }
            kept.push(lits(&once));
        }
        Checker::with_lrat(nvars(cnf), &kept, true, apply_deletions, &left_out, &repeats)
    }

    #[test]
    fn the_certificate_of_each_case() {
        for (name, cnf, proof, want) in CASES {
            // and the same without a parser, with every clause as the file has it
            let whole: Vec<_> = clauses(cnf).iter().map(|c| lits(c)).collect();
            let whole = Checker::with_lrat(nvars(cnf), &whole, true, true, &[], &[]);
            for mut c in [checker(cnf, true), whole] {
                c.check(&steps(proof));
                assert_eq!(c.take_lrat().trim_end().replace('\n', " / "), *want, "{name}");
            }
        }
    }

    #[test]
    fn a_certificate_can_be_taken_a_piece_at_a_time() {
        let mut c = checker("1 2 0 1 -2 0 -1 2 0 -1 -2 0", true);
        assert_eq!(c.take_lrat(), "");
        assert!(c.check_step(false, &[0]));
        assert_eq!(c.take_lrat(), "5 1 0 1 2 0\n");
        assert!(c.check_step(false, &[]));
        assert_eq!(c.take_lrat(), "6 0 5 3 4 0\n");
        assert!(c.check_step(false, &[]), "a refutation is final");
        assert_eq!(c.take_lrat(), "", "and its last line is written once");
    }

    #[test]
    fn deletions_switched_off_leave_no_line() {
        let mut c = checker("1 2 0 1 -2 0 -1 2 0 -1 -2 0", false);
        assert!(c.check(&steps("d 1 2 0 1 0 0")).ok);
        assert_eq!(c.take_lrat(), "5 1 0 1 2 0\n6 0 5 3 4 0\n");
    }

    #[test]
    fn a_checker_that_was_not_asked_writes_nothing() {
        let mut c = Checker::new(1, &[vec![0], vec![1]], true, true);
        assert!(c.check(&[]).ok);
        assert_eq!(c.take_lrat(), "");
    }
}
