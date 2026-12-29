# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Carlo Perassi. Licensed under the Apache License 2.0.
"""DRAT proof emission and an independent DRAT proof checker.

Why this file exists
--------------------
A SAT solver that answers SAT hands you a model, and a model is checkable in
linear time by anyone.  A solver that answers UNSAT hands you nothing -- and
UNSAT is exactly the answer people build safety arguments on.  The community's
answer is the **DRAT** proof format: the solver logs every clause it learns and
every clause it deletes, and a separate program replays the log and certifies
that the empty clause really follows.

This module implements both halves, and the checker deliberately shares *no*
code with the solver: it has its own propagation engine, its own clause store
and its own watch scheme.  A checker built out of the solver's own machinery
would certify the solver's bugs along with its results.

The two inference rules
-----------------------
**RUP** (reverse unit propagation).  A clause ``C = l1 v ... v lk`` is RUP with
respect to a formula ``F`` when assigning every ``li`` false and running unit
propagation on ``F`` yields a conflict.  That is precisely the statement that
``F`` entails ``C`` by a resolution derivation the checker can rediscover in
linear time.  Every clause a CDCL solver learns is RUP by construction: the
first-UIP clause is a resolvent chain over the trail.

**RAT** (resolution asymmetric tautology), the strictly stronger rule that puts
the "A" in DRAT.  ``C`` is RAT on pivot literal ``p in C`` w.r.t. ``F`` when for
every clause ``D`` of ``F`` containing ``~p``, the resolvent
``C u (D \\ {~p})`` is RUP.  RAT clauses need not be entailed by ``F`` -- they
only preserve satisfiability -- which is what lets a proof justify
*inprocessing* steps such as blocked-clause addition and bounded variable
elimination that add clauses no resolution proof would produce directly.

Both rules are checked here.  RUP is tried first because it succeeds for the
overwhelming majority of lines and costs one propagation.

Deletion
--------
Deletion lines are honoured, with one exception: **a deletion is ignored when
the clause, as a set, is unit under the root assignment** -- exactly one literal
true and all the others false.  Clauses of at most one literal are ignored as
well.  Every clause that propagated a root literal has that shape for as long as
the root assignment stands, so this keeps every reason clause, and every root
literal stays supported by a live clause.  Testing only the length was not
enough: a reason of two or more literals was erased while the literal it implied
stayed true, and a satisfiable formula could then be refuted through a RAT step
that no longer saw the clause.  tests/test_deleted_reasons.py has the proof.

This is drat-trim's operational reading of deletion (Rebola-Pardo and Biere,
2018), approximated by the root-unit test: a clause that merely looks like a
reason is kept along with the real ones.  Ignoring a deletion is always sound for
an UNSAT certificate, since it only leaves the checker with *more* clauses to
satisfy.  An ignored clause stays in place for RUP and RAT alike, so RAT, which
is *not* monotone, sees the clauses present minus the deletions that were
applied, and `ignored_deletions` counts the ones that were not.

Formats
-------
Text DRAT: DIMACS literals, each clause terminated by ``0``, deletions
prefixed by ``d``. Solvers write one clause per line::

    -1 2 0
    d 1 -2 3 0
    0

but line breaks are only whitespace, as they are to drat-trim, so
``-1 2 0 d 1 -2 3 0 0`` is the same proof. The ``0`` on its own is the empty
clause: the end of the proof.
"""

from __future__ import annotations

import contextlib
import io
import os
from typing import Iterable, Sequence, TextIO

from .cnf import CNF, HEADER_VARS_FLOOR, _LINE_SPACE, _int, _lines, _refuse_stray_cr, _tokens
from .lits import F, T, U, from_dimacs, to_dimacs
from .lrat import Certificate

__all__ = [
    "ProofWriter",
    "NullProof",
    "MemoryProof",
    "DRATChecker",
    "CheckResult",
    "parse_proof",
    "check_proof",
]


# --------------------------------------------------------------------------
# emission
# --------------------------------------------------------------------------


class NullProof:
    """A proof sink that discards everything (the default in the solver)."""

    __slots__ = ()

    def add(self, lits: Iterable[int]) -> None:  # pragma: no cover - trivial
        pass

    def delete(self, lits: Iterable[int]) -> None:  # pragma: no cover - trivial
        pass

    def close(self) -> None:  # pragma: no cover - trivial
        pass


class ProofWriter:
    """Writes a text DRAT proof to a file or stream.

    Literals arrive in internal encoding and are converted to DIMACS on the
    way out, which is the only place in the solver where that conversion
    happens during solving.
    """

    __slots__ = ("out", "_own", "n_add", "n_del", "buffered", "_buf")

    def __init__(self, target, buffered: bool = True) -> None:
        if isinstance(target, (str, os.PathLike)):
            self.out = open(target, "w", encoding="ascii")
            self._own = True
        else:
            self.out = target
            self._own = False
        self.n_add = 0
        self.n_del = 0
        self.buffered = buffered
        self._buf: list[str] = []

    def _emit(self, s: str) -> None:
        if self.buffered:
            self._buf.append(s)
            if len(self._buf) >= 4096:
                self.out.write("".join(self._buf))
                self._buf.clear()
        else:
            self.out.write(s)

    def add(self, lits: Iterable[int]) -> None:
        # Materialise before doing anything else. The signature says Iterable,
        # and a generator is consumed by the join -- testing it for emptiness
        # afterwards inspects an exhausted generator, which is always truthy,
        # so an empty clause came out as " 0\n" with a leading space.
        lits = tuple(lits)
        self.n_add += 1
        body = " ".join(str(to_dimacs(l)) for l in lits)
        self._emit(f"{body} 0\n" if lits else "0\n")

    def delete(self, lits: Iterable[int]) -> None:
        lits = tuple(lits)
        self.n_del += 1
        self._emit("d " + " ".join(str(to_dimacs(l)) for l in lits) + " 0\n")

    def flush(self) -> None:
        if self._buf:
            self.out.write("".join(self._buf))
            self._buf.clear()
        try:
            self.out.flush()
        except Exception:  # pragma: no cover - stream without flush
            pass

    def close(self) -> None:
        self.flush()
        if self._own:
            self.out.close()

    def __enter__(self) -> "ProofWriter":
        return self

    def __exit__(self, *exc) -> None:
        self.close()


class MemoryProof:
    """Collects proof steps in memory as ``('a'|'d', tuple_of_internal_lits)``.

    Used by the test suite so a solve/check round trip needs no filesystem.
    """

    __slots__ = ("steps",)

    def __init__(self) -> None:
        self.steps: list[tuple[str, tuple[int, ...]]] = []

    def add(self, lits: Iterable[int]) -> None:
        self.steps.append(("a", tuple(lits)))

    def delete(self, lits: Iterable[int]) -> None:
        self.steps.append(("d", tuple(lits)))

    def close(self) -> None:
        pass

    def to_text(self) -> str:
        out = io.StringIO()
        for kind, lits in self.steps:
            if kind == "d":
                out.write("d ")
            out.write(" ".join(str(to_dimacs(l)) for l in lits))
            out.write(" 0\n" if lits else "0\n")
        return out.getvalue()

    @property
    def n_add(self) -> int:
        return sum(1 for k, _ in self.steps if k == "a")

    @property
    def n_del(self) -> int:
        return sum(1 for k, _ in self.steps if k == "d")


def parse_proof(text: str) -> list[tuple[str, tuple[int, ...]]]:
    """Parse a text DRAT proof into internal-literal steps.

    Proofs arrive from other people's solvers, so this reports *where* it gave
    up. `cnf.parse_dimacs` has always named the line and the token; this did
    not, and a malformed `.drat` produced a bare "invalid literal for int()"
    from the middle of a checker.

    A proof is a stream of clauses, each ended by ``0``. Line breaks are only
    whitespace, as in drat-trim, which reads the file with ``fscanf(" %i ")``:
    ``1 0 2 0`` is two clauses and a clause may span lines. A ``d`` opens a
    deletion, and only at the start of a clause. Lines whose first character
    is ``c`` are comments, and a comment runs to the newline: a form feed does
    not end it. CRLF reads, and CR-only line endings raise. Tokens are separated
    by ASCII whitespace, and an integer is ``-?[0-9]+``.

    This used to be read one line at a time, stopping at a line's first ``0``
    and ignoring the rest. So ``1 0 0`` lost its empty clause, and worse, a
    step after the ``0`` was never checked: ``1 2 0 3 0`` with an invalid
    ``(3)`` was reported as "every step verified". Anything that is not a
    clause now raises instead of being skipped.
    """
    steps: list[tuple[str, tuple[int, ...]]] = []
    kind = "a"
    lits: list[int] = []
    opened = 0                     # line where the open clause began, or 0
    for lineno, raw in enumerate(_lines(text), 1):
        line = raw.strip(_LINE_SPACE)
        if not line or line[0] == "c":
            continue
        _refuse_stray_cr(lineno, line)
        for tok in _tokens(line):
            num = tok
            if tok[0] == "d":
                if opened:
                    raise ValueError(
                        f"proof line {lineno}: {tok!r} inside a clause (a "
                        f"deletion can only start one)")
                kind, opened = "d", lineno
                num = tok[1:]      # `d1 2 0` has always been accepted
                if not num:
                    continue
            try:
                d = _int(num)
            except ValueError:
                raise ValueError(
                    f"proof line {lineno}: bad token {tok!r}") from None
            if d == 0:
                steps.append((kind, tuple(lits)))
                kind, lits, opened = "a", [], 0
                continue
            # No bound here. Parsing allocates nothing per variable; only the
            # checker does, and only it knows the formula. Bounding by this
            # text's length refused `6 0` for a seven-variable formula --
            # `check_proof` bounds against formula *and* proof instead.
            lits.append(from_dimacs(d))
            opened = opened or lineno
    if opened:
        raise ValueError(
            f"proof line {opened}: clause not terminated by 0 before the end "
            f"of the proof")
    return steps


# --------------------------------------------------------------------------
# the checker's own propagation engine
# --------------------------------------------------------------------------


class _Prop:
    """A minimal two-watched-literal propagator, independent of the solver.

    Kept deliberately small and dumb: no heuristics, no learning, no clause
    deletion during propagation.  Correctness here is worth more than speed,
    because everything else in this project is checked against it.
    """

    __slots__ = ("nvars", "val", "trail", "watches", "units", "clauses",
                 "reason", "conflict")

    def __init__(self, nvars: int) -> None:
        self.nvars = nvars
        self.val = bytearray(2 * nvars)
        self.trail: list[int] = []
        self.watches: list[list] = [[] for _ in range(2 * nvars)]
        self.units: list[int] = []       # handles of the clauses of one literal
        self.clauses: list[list[int] | None] = []
        # Written here and read only by `lrat.Certificate`: no verdict uses them.
        #: per variable, the handle of the clause that set it, -1 if assumed
        self.reason: list[int] = [-1] * nvars
        #: handle of the clause the last conflict falsified, -1 if there is none
        self.conflict = -1

    def grow(self, nvars: int) -> None:
        while self.nvars < nvars:
            self.nvars += 1
            self.val.extend((U, U))
            self.reason.append(-1)
            self.watches.append([])
            self.watches.append([])

    # -- clause store -------------------------------------------------------

    def attach(self, lits: list[int]) -> int:
        """Register a clause; returns its handle (index)."""
        h = len(self.clauses)
        self.clauses.append(lits)
        if len(lits) >= 2:
            self.watches[lits[0] ^ 1].append(h)
            self.watches[lits[1] ^ 1].append(h)
        elif len(lits) == 1:
            self.units.append(h)
        return h

    def clause(self, h: int) -> list[int]:
        """The clause of a handle that is in use, as a reason is.

        `DRATChecker` ignores a deletion that would take a reason from the root,
        and above the root nothing is deleted.
        """
        lits = self.clauses[h]
        assert lits is not None
        return lits

    def detach(self, h: int) -> None:
        lits = self.clauses[h]
        if lits is None:
            return
        if len(lits) >= 2:
            for a in (lits[0], lits[1]):
                ws = self.watches[a ^ 1]
                try:
                    ws.remove(h)
                except ValueError:
                    pass
        self.clauses[h] = None

    # -- assignment ---------------------------------------------------------

    def assign(self, lit: int, reason: int = -1) -> bool:
        """Set ``lit`` true.  Returns False if that contradicts the trail."""
        v = self.val[lit]
        if v == T:
            return True
        if v == F:
            return False
        self.val[lit] = T
        self.val[lit ^ 1] = F
        self.reason[lit >> 1] = reason
        self.trail.append(lit)
        return True

    def backtrack(self, size: int) -> None:
        trail = self.trail
        val = self.val
        for i in range(len(trail) - 1, size - 1, -1):
            lit = trail[i]
            val[lit] = U
            val[lit ^ 1] = U
        del trail[size:]

    def propagate(self, qhead: int) -> bool:
        """Propagate from ``qhead``; True means a conflict was found."""
        val = self.val
        watches = self.watches
        trail = self.trail
        clauses = self.clauses
        while qhead < len(trail):
            p = trail[qhead]
            qhead += 1
            false_lit = p ^ 1
            ws = watches[p]
            i = j = 0
            n = len(ws)
            conflict = False
            while i < n:
                h = ws[i]
                lits = clauses[h]
                if lits is None:  # detached during this pass
                    i += 1
                    continue
                if lits[0] == false_lit:
                    lits[0] = lits[1]
                    lits[1] = false_lit
                first = lits[0]
                if val[first] == T:
                    ws[j] = h
                    i += 1
                    j += 1
                    continue
                found = False
                for k in range(2, len(lits)):
                    lk = lits[k]
                    if val[lk] != F:
                        lits[1] = lk
                        lits[k] = false_lit
                        watches[lk ^ 1].append(h)
                        found = True
                        break
                if found:
                    i += 1
                    continue
                ws[j] = h
                i += 1
                j += 1
                if val[first] == F:
                    conflict = True
                    self.conflict = h
                    while i < n:
                        ws[j] = ws[i]
                        i += 1
                        j += 1
                    break
                self.assign(first, h)
            del ws[j:]
            if conflict:
                return True
        return False


# --------------------------------------------------------------------------
# checker
# --------------------------------------------------------------------------


class CheckResult:
    """Outcome of a proof check."""

    __slots__ = (
        "ok",
        "reason",
        "steps",
        "rup_steps",
        "rat_steps",
        "deletions",
        "ignored_deletions",
        "resolvents_checked",
        "failed_step",
        "failed_clause",
        "reached_empty",
    )

    def __init__(self) -> None:
        self.ok = False
        self.reason = ""
        self.steps = 0
        self.rup_steps = 0
        self.rat_steps = 0
        self.deletions = 0
        self.ignored_deletions = 0
        self.resolvents_checked = 0
        self.failed_step = -1
        self.failed_clause: tuple[int, ...] | None = None
        self.reached_empty = False

    def __bool__(self) -> bool:
        return self.ok

    def __repr__(self) -> str:
        verdict = "VERIFIED" if self.ok else "REJECTED"
        return f"<CheckResult {verdict}: {self.reason}>"

    def report(self) -> str:
        head = "s VERIFIED" if self.ok else "s NOT VERIFIED"
        lines = [
            head,
            f"c {self.reason}",
            f"c proof steps checked : {self.steps}",
            f"c   by RUP            : {self.rup_steps}",
            f"c   by RAT            : {self.rat_steps} "
            f"({self.resolvents_checked} resolvents checked)",
            f"c deletions applied   : {self.deletions} "
            f"({self.ignored_deletions} ignored: unit at the root, or absent)",
        ]
        if not self.ok and self.failed_clause is not None:
            body = " ".join(str(to_dimacs(l)) for l in self.failed_clause)
            lines.append(f"c first bad step {self.failed_step}: {body} 0")
        return "\n".join(lines)


class DRATChecker:
    """Forward DRAT checker.

    Forward means the proof is replayed in order and every addition is verified
    against the clauses present at that moment.  Backward checking (drat-trim's
    default) is faster on huge proofs because it skips lines that never
    contribute to the empty clause, but forward checking is what you want for a
    *self*-check: it verifies every step the solver actually took, including
    the ones that turned out to be useless, so a bug in a rarely-exercised
    inference cannot hide behind trimming.

    The exception is that a refutation is final.  Once unit propagation at the
    root reaches a conflict, later deletions cannot undo it and every later
    addition passes, whatever clauses remain.  That is sound: every step up to
    there preserved satisfiability, so a satisfiable input cannot reach it.  An
    input propagation refutes on its own gets ``ok=True`` and
    ``reached_empty=True`` without the proof being read at all.

    ``lrat`` is a text stream for an LRAT certificate of the accepted steps; see
    `dratify.lrat`.  It has no part in any verdict.  When it raises, so does the
    step, and the checker refuses to go on: it may lack the clause by then, and
    the certificate lacks the line.
    """

    def __init__(self, formula: CNF, check_rat: bool = True,
                 apply_deletions: bool = True, *, lrat: TextIO | None = None,
                 _used: int | None = None):
        self.formula = formula
        self.check_rat = check_rat
        self.apply_deletions = apply_deletions
        # Sized by the variables the clauses actually use, not by the header:
        # a header may declare far more than a formula mentions, and both
        # arrays grow on demand (`_grow`) for anything a later clause or proof
        # step introduces. A one-line `p cnf 1000000 0` therefore costs nothing.
        # `check_proof` has already validated the formula, and passes `_used`.
        used = _validate_clauses(formula) if _used is None else _used
        self.prop = _Prop(used)
        # clause key -> list of live handles, for deletion lookup
        self._index: dict[tuple[int, ...], list[int]] = {}
        self._occ: list[list[int]] = [[] for _ in range(2 * used)]
        self.result = CheckResult()
        self._mentioned = 0     # literal occurrences seen by `check_step`
        self._root_conflict = False
        for c in formula.clauses:
            # A clause is a set. `CNF.add` drops repeats, but `clauses` can be
            # written directly, and `(x x)` read as two literals is never unit.
            h = self._insert(list(dict.fromkeys(c)))
            if not c:
                # the input already contains the empty clause: nothing to prove
                self._root_conflict = True
                self.prop.conflict = h
        self._root_conflict = self._root_conflict or self._propagate_root()
        self._input_refuted = self._root_conflict
        # What `_is_rup` and `_is_rat` found, for the certificate and nothing else.
        self._hints: list[int] = []
        self._candidates: list[tuple[int, list[int]]] = []
        self._lrat = None if lrat is None else Certificate(
            lrat, self.prop, formula)
        if self._lrat is not None:
            self._lrat.root(self._root_conflict)

    # -- clause bookkeeping -------------------------------------------------

    @staticmethod
    def _key(lits: Sequence[int]) -> tuple[int, ...]:
        return tuple(sorted(set(lits)))

    def _grow(self, lits: Sequence[int]) -> None:
        need = max((l >> 1) + 1 for l in lits) if lits else 0
        if need > self.prop.nvars:
            self.prop.grow(need)
            while len(self._occ) < 2 * self.prop.nvars:
                self._occ.append([])

    def _insert(self, lits: list[int]) -> int:
        self._grow(lits)
        h = self.prop.attach(lits)
        self._index.setdefault(self._key(lits), []).append(h)
        for l in lits:
            self._occ[l].append(h)
        return h

    def _erase(self, lits: Sequence[int]) -> bool:
        handles = self._index.get(self._key(lits))
        if not handles:
            return False
        h = handles.pop()
        stored = self.prop.clauses[h]
        self.prop.detach(h)
        if self._lrat is not None:
            self._lrat.deleted(h)
        if stored is not None:
            for l in stored:
                try:
                    self._occ[l].remove(h)
                except ValueError:
                    pass
        return True

    # -- propagation helpers ------------------------------------------------

    def _propagate_root(self) -> bool:
        """Propagate all unit clauses into the persistent trail."""
        prop = self.prop
        for h in prop.units:
            if not prop.assign(prop.clause(h)[0], h):
                prop.conflict = h
                return True
        return prop.propagate(0)

    def _is_rup(self, lits: Sequence[int]) -> bool:
        """True when negating ``lits`` and propagating yields a conflict."""
        if self._root_conflict:
            return True            # a refutation is final: see the class docstring
        prop = self.prop
        mark = len(prop.trail)
        conflict = False
        for l in lits:
            if prop.val[l] == T:
                # the clause is already satisfied at root: its negation is
                # immediately inconsistent, so RUP holds trivially
                conflict = True
                prop.conflict = -1
                break
            if not prop.assign(l ^ 1):
                conflict = True
                break
        if not conflict:
            conflict = prop.propagate(mark)
        if conflict and self._lrat is not None:
            self._hints = self._lrat.hints(lits, mark)
        prop.backtrack(mark)
        return conflict

    def _unit_at_root(self, lits: Sequence[int]) -> bool:
        """Exactly one literal true at the root and all the others false.

        Every reason clause looks like this, so a deletion that passes this
        test is ignored: the root assignment is never undone, and erasing the
        clause would leave a root literal resting on nothing. Not asked once
        the root has conflicted. Propagation stopped part way there, at a point
        that depends on watch order, so the answer would too, and by then
        nothing a deletion does can matter.
        """
        val = self.prop.val
        true = 0
        for l in lits:
            v = val[l]
            if v == U:
                return False
            if v == T:
                true += 1
        return true == 1

    def _is_rat(self, lits: Sequence[int]) -> bool:
        """RAT on the first literal, the pivot convention DRAT mandates."""
        self._candidates = []
        if not lits:
            return False
        pivot = lits[0]
        neg = pivot ^ 1
        if neg >= len(self._occ):
            return True  # no clause contains ~pivot: vacuously RAT
        clause_set = set(lits)
        for h in list(self._occ[neg]):
            d = self.prop.clauses[h]
            if d is None:
                continue
            resolvent = list(lits)
            tautology = False
            for l in d:
                if l == neg:
                    continue
                if (l ^ 1) in clause_set:
                    tautology = True
                    break
                if l not in clause_set:
                    resolvent.append(l)
            if tautology:
                self._candidates.append((h, []))
                continue
            self.result.resolvents_checked += 1
            if not self._is_rup(resolvent):
                return False
            self._candidates.append((h, self._hints))
        return True

    # -- driver -------------------------------------------------------------

    def check_step(self, kind: str, lits: Sequence[int]) -> bool:
        """Check one step, after refusing anything that is not a step.

        Python reads a negative index from the end of an array, so an unchecked
        literal is not an error here, it is a wrong answer.
        """
        if self._lrat is not None:
            self._lrat.whole()
        self._validate_next(self.result.steps + 1, kind, lits)
        return self._step(kind, lits)

    def _validate_next(self, i: int, kind, lits) -> None:
        _validate_shape((kind, lits))
        self._mentioned += len(lits)
        nvars = self.formula.nvars
        _validate_step(i, kind, lits, nvars, _literal_limit(nvars, self._mentioned))

    def _step(self, kind: str, lits: Sequence[int]) -> bool:
        """`check_step` for a step that has already been validated."""
        r = self.result
        r.steps += 1
        # A clause is a set: `1 1 0` is the clause (1). Everything below
        # counted occurrences, so a repeated literal made a unit lemma look
        # like two free literals -- it never became unit at the root, and a
        # valid proof was rejected -- and `d 1 1 0` slipped past the length test
        # for deletions. Removing repeats here covers RUP, RAT,
        # storage and deletion at once; keeping the first occurrence keeps the
        # RAT pivot. A rejected step is still reported as the proof wrote it.
        written = lits
        if len(set(lits)) != len(lits):
            lits = list(dict.fromkeys(lits))
        # A proof may introduce variables the formula never mentions -- that is
        # exactly what an extended-resolution / definition-introduction step
        # does -- so the propagator has to grow before the literal is touched.
        if lits:
            self._grow(lits)
        if kind == "d":
            if len(lits) <= 1:
                r.ignored_deletions += 1
                return True
            if self.apply_deletions:
                if (not self._root_conflict and not self._unit_at_root(lits)
                        and self._erase(lits)):
                    r.deletions += 1
                else:
                    r.ignored_deletions += 1
            return True
        # addition
        lrat = None if self._root_conflict else self._lrat
        if self._is_rup(lits):
            r.rup_steps += 1
            if lrat is not None:
                lrat.lemma(lits, self._hints)
        elif self.check_rat and self._is_rat(lits):
            r.rat_steps += 1
            if lrat is not None:
                lrat.lemma(lits, (), self._candidates)
        else:
            r.failed_step = r.steps
            r.failed_clause = tuple(written)
            r.reason = (
                "clause is neither RUP nor RAT with respect to the "
                "clauses available at this point"
                if self.check_rat
                else "clause is not RUP (RAT checking disabled)"
            )
            return False
        if not lits:
            r.reached_empty = True
            if self._lrat is not None:
                self._lrat.seal()
            return True
        self._add_lemma(lits)
        if lrat is not None:
            lrat.root(self._root_conflict)
        return True

    def _add_lemma(self, lits: Sequence[int]) -> None:
        """Store a verified lemma and bring the root assignment up to date.

        The root assignment is propagated once and never revisited, so a new
        clause has to be reconciled with it on arrival. Attaching it watching
        its first two literals regardless of their values -- as this did --
        loses a lemma that is already unit at the root: its last literal
        should become true there and propagate, and nothing ever made it so.
        Later lemmas that depended on that implication were rejected. Found in
        a CaDiCaL proof that drat-trim verifies; tests/test_root_units.py.

        The fix is the usual one for adding a clause under a non-empty
        assignment: watch literals that are not false, and if at most one
        is, the clause is unit (or falsified) at the root, so act on it now.
        Only the stored copy is reordered; the step's own literal order, which
        fixes the RAT pivot, was used before this point and is untouched.
        """
        val = self.prop.val
        if any(val[l] == T for l in lits):
            self._insert(list(lits))       # satisfied at the root: inert
            return
        free = [l for l in lits if val[l] != F]
        stored = free + [l for l in lits if val[l] == F]
        h = self._insert(stored)
        if len(free) >= 2:
            return
        if not free:
            # falsified at the root: the clause set is now refuted outright
            self._root_conflict = True
        elif self.prop.assign(free[0], h):
            if self.prop.propagate(len(self.prop.trail) - 1):
                self._root_conflict = True
        else:
            self._root_conflict = True

    def check(self, steps: Iterable[tuple[str, Sequence[int]]]) -> CheckResult:
        if self._lrat is not None:
            self._lrat.whole()
        shaped = map(_validate_shape, steps)
        if self._input_refuted:
            # The proof goes unread, but what `check_proof` would refuse is still
            # refused here: a malformed proof is not made fine by a formula.
            for i, (kind, lits) in enumerate(shaped, self.result.steps + 1):
                self._validate_next(i, kind, lits)
            shaped = ()
        return self._replay(shaped, self.check_step)

    def _replay(self, steps, step) -> CheckResult:
        """Read ``steps`` and conclude, on a checker that may already be in use.

        This tested `_root_conflict` on entry, which a verified lemma also sets,
        so a second call claimed the input was refuted and reported an empty
        clause nobody derived. Only the input being refuted skips the proof, and
        a proof that is already over, one way or the other, is not read further.
        """
        r = self.result
        if self._input_refuted:
            r.ok = True
            r.reached_empty = True
            r.reason = "input formula is refuted by unit propagation alone"
            if self._lrat is not None:
                self._lrat.seal()
            return r
        if r.failed_step != -1:
            r.ok = False
            return r
        if not r.reached_empty:
            for kind, lits in steps:
                if not step(kind, lits):
                    r.ok = False
                    return r
                if r.reached_empty:
                    break
        if r.reached_empty:
            r.ok = True
            r.reason = "empty clause derived and every step verified"
        else:
            r.ok = False
            r.reason = (
                "every step verified, but the proof never derives the empty clause"
            )
        return r


#: Rust's `Lit` is a u32 holding ``2v + 1``, so this is the most variables any
#: engine can name. Past it the native binding raises a bare OverflowError.
_MAX_VARS = 1 << 31


def _validate_clauses(formula: CNF) -> int:
    """Refuse clauses the checkers cannot interpret; return the variables used.

    `CNF.add` validates what comes through it, but `clauses` is a public list.
    A negative literal written there got a refutation of a satisfiable formula
    out of the Python checker and an OverflowError out of the native one.
    """
    used = 0
    for i, clause in enumerate(formula.clauses, 1):
        for lit in clause:
            if not isinstance(lit, int) or isinstance(lit, bool) or lit < 0:
                raise ValueError(
                    f"formula clause {i}: {lit!r} is not an internal literal. "
                    f"Internal literals are non-negative integers; use "
                    f"lits.from_dimacs or CNF.add_dimacs for signed DIMACS input.")
            var = (lit >> 1) + 1
            if var > used:
                used = var
    if used > _MAX_VARS:
        raise ValueError(
            f"the formula names variable {used}; at most {_MAX_VARS} can be held")
    return used


def _literal_limit(nvars: int, occurrences: int) -> int:
    """How many variables a proof of a formula may name.

    This guards against a literal sizing the arrays: one short line could ask for
    10^11 variables. It is not a claim about validity. Numbering is free, so a
    fresh variable may leave any gap, and bounding by what a proof mentions refused
    `50 0` on a two-variable formula.

    So: everything in the formula, and past that `HEADER_VARS_FLOOR` more, the
    amount `parse_dimacs` already accepts from any file on the same reasoning. A
    proof with more literal occurrences than that may go as far as it has
    occurrences, which is what a long extended-resolution proof needs. Only the
    steps count: the text's length used to, so a comment could decide it.
    """
    return min(nvars + max(occurrences, HEADER_VARS_FLOOR), _MAX_VARS)


def _validate_shape(step):
    """A step is a 2-tuple, and its literals have an order: the first is the pivot.

    A set passed the loop over its literals, and then Python raised TypeError at
    `lits[0]` while native took whatever order `list()` gave it.
    """
    if not (isinstance(step, tuple) and len(step) == 2
            and isinstance(step[1], (tuple, list))):
        raise ValueError(
            f"a proof step must be (kind, literals), with the literals a tuple "
            f"or a list; got {step!r}")
    return step


def _validate_step(i: int, kind, lits, nvars: int, limit: int) -> None:
    """One step, numbered ``i``, with literals naming at most ``limit`` variables."""
    if kind not in ("a", "d"):
        raise ValueError(
            f"proof step {i}: kind must be 'a' or 'd', got {kind!r}")
    for lit in lits:
        if not isinstance(lit, int) or isinstance(lit, bool) or lit < 0:
            raise ValueError(
                f"proof step {i}: {lit!r} is not an internal literal. "
                f"Internal literals are non-negative integers; use "
                f"lits.from_dimacs for signed DIMACS input.")
        if (lit >> 1) + 1 > limit:
            raise ValueError(
                f"proof step {i}: literal {to_dimacs(lit)} names variable "
                f"{(lit >> 1) + 1}, but a {nvars}-variable formula "
                f"and this proof can account for at most {limit}")


def _validate_steps(formula: CNF, steps: list) -> None:
    """Refuse steps the checkers cannot interpret safely, before either runs.

    Two holes, both on the paths that skip the text parser (a list of steps,
    a `MemoryProof`):

    * **A negative literal bought a refutation.** Internal literals are
      non-negative. The pure-Python checker indexed its value array with a
      negative one -- Python counts from the end -- and accepted refutations
      of satisfiable formulas: ``[("a", (-5,)), ("a", ())]`` against
      ``1 2 / -2 3`` returned ok=True. Passing DIMACS integers here is the
      mistake AGENTS.md calls the most common.
    * **A huge literal sized the arrays.** The text path was bounded, wrongly
      (by the proof's length, which refused valid short proofs); lists were
      not bounded at all, so one literal could ask for 10^11 variables. See
      `_literal_limit`.
    """
    occurrences = 0
    for step in steps:
        occurrences += len(_validate_shape(step)[1])
    limit = _literal_limit(formula.nvars, occurrences)
    for i, (kind, lits) in enumerate(steps, 1):
        _validate_step(i, kind, lits, formula.nvars, limit)


def check_proof(
    formula: CNF,
    proof,
    check_rat: bool = True,
    apply_deletions: bool = True,
    engine: str = "auto",
    lrat: "str | os.PathLike[str] | TextIO | None" = None,
) -> CheckResult:
    """Check ``proof`` against ``formula``.

    ``proof`` may be a :class:`MemoryProof`, a list of steps, or proof text.

    ``lrat`` is a path or a text stream for an LRAT certificate, which a verified
    checker such as ``cake_lpr`` can check in turn. It refutes the formula when
    the result is ``ok``, and stops short of the empty clause otherwise. Clauses go
    by number, so check it against the text the formula was parsed from, or
    against `write_dimacs` output for a formula built in Python or changed since.
    Both checkers write the same one. A native module can be too old to, and then
    ``"auto"`` means the Python checker here.

    ``engine`` selects the implementation: ``"native"`` (Rust), ``"python"``,
    or ``"auto"`` -- native when the module is built, Python otherwise.

    The Python checker is **not** obsolete and is not going anywhere. It is the
    independent implementation that makes agreement meaningful: a checker
    exists to disagree with a buggy solver, so having only one -- written by
    the same author, against the same mental model as the solver -- is exactly
    the situation to distrust. The test suite runs both over every proof,
    including the corrupted ones, and requires identical verdicts.
    """
    if isinstance(proof, MemoryProof):
        steps: Iterable = proof.steps
    elif isinstance(proof, str):
        steps = parse_proof(proof)
    else:
        steps = proof
    steps = list(steps)
    used = _validate_clauses(formula)
    _validate_steps(formula, steps)

    if engine not in ("auto", "native", "python"):
        raise ValueError(f"unknown checker engine {engine!r}")
    native = None if engine == "python" else _native_module()
    if engine == "native" and native is None:
        from . import _nativeinfo as _n

        raise RuntimeError(_n.BUILD_HINT)
    if lrat is not None and not hasattr(native, "check_proof_lrat"):
        if engine == "native":
            raise ValueError(f"the native checker {native!r} does not write LRAT; "
                             f"use engine='auto' or 'python'")
        native = None

    sink = (open(lrat, "w", encoding="ascii", newline="\n")
            if isinstance(lrat, (str, os.PathLike))
            else contextlib.nullcontext(lrat))
    with sink as out:
        if native is not None:
            return _native_check(formula, steps, check_rat, apply_deletions,
                                 used, out, native)
        checker = DRATChecker(formula, check_rat=check_rat,
                              apply_deletions=apply_deletions, lrat=out,
                              _used=used)
        return checker._replay(steps, checker._step)


#: A native checker registered by another package, or None.
#:
#: `dratify` does not ship Python bindings for its Rust checker yet. Something
#: that already has them -- `cdclkit`, which embeds the same crate -- can hand
#: one over rather than letting `engine="auto"` fall back to the pure-Python
#: checker, which is roughly 15x slower (see bench/repro.py).
#:
#: The registered module must expose `check_proof` with the same signature as
#: the built-in native path below. If it has `check_proof_lrat` too, which also
#: takes the places of the clauses the parser left out and of those it took a
#: repeated literal from, and returns the result with an LRAT certificate, it is
#: used for `check_proof(..., lrat=)`.
_registered_native = None


def register_native(module) -> None:
    """Offer a native checker implementation to `check_proof`.

    Call with a module exposing `check_proof`, or with None to unregister.
    `dratify_native` is preferred when it is installed; this is the seam for
    everyone else.

    What is handed over here decides whether a proof is accepted, so the
    contract is enforced rather than assumed: see `_native_check`, which
    rejects a malformed result instead of unpacking it into a verdict.
    """
    global _registered_native
    if module is not None and not hasattr(module, "check_proof"):
        raise TypeError(
            f"a native checker must expose check_proof; {module!r} does not")
    _registered_native = module


def native_implementation():
    """The module `engine="native"` would use, or None.

    `dratify_native` wins over anything registered, so a caller who registered
    an implementation and got different behaviour has a way to find out why.
    """
    return _native_module()


def _native_module():
    try:
        import dratify_native
        if hasattr(dratify_native, "check_proof"):
            return dratify_native
    except Exception:
        # not just ImportError: a broken wheel raises OSError or RuntimeError
        # at import, and that must not escape `native_available()`.
        pass
    return _registered_native


#: what `check_proof` unpacks from a native implementation, in order
_NATIVE_FIELDS = ("ok", "reason", "steps", "rup_steps", "rat_steps",
                  "deletions", "ignored_deletions", "resolvents_checked",
                  "failed_step", "reached_empty")


def _native_check(formula: CNF, steps, check_rat: bool, apply_deletions: bool,
                  used: int | None = None, lrat: TextIO | None = None,
                  native=None):
    """Run the native checker, or return None when it is unavailable.

    It is given the variables the clauses use and not `formula.nvars`, as the
    Python checker sizes itself: it grows for a step's literals, and a count on a
    `CNF` is free to be larger than a u32.
    """
    native = native or _native_module()
    if native is None:
        return None
    if used is None:
        used = _validate_clauses(formula)

    args = {"nvars": used, "clauses": [list(c) for c in formula.clauses]}
    if lrat is not None:
        args["left_out"], args["repeats"] = map(list, formula._places())
    args |= {"steps": [(kind == "d", list(lits)) for kind, lits in steps],
             "check_rat": check_rat,
             "apply_deletions": apply_deletions}
    try:
        raw = (native.check_proof if lrat is None
               else native.check_proof_lrat)(*args.values())
    except TypeError as e:
        raise TypeError(
            f"the registered native checker {native!r} does not accept "
            f"the expected arguments ({', '.join(args)}): {e}") from None
    if lrat is not None:
        if not (isinstance(raw, tuple) and len(raw) == 2 and isinstance(raw[1], str)):
            raise TypeError(
                f"the native checker {native!r} returned {type(raw).__name__}, "
                f"expected a result and an LRAT certificate")
        raw, certificate = raw

    # A foreign module decides whether a proof is accepted. Unpacking its
    # result blindly turns a version skew into "not enough values to unpack"
    # raised from inside a checker -- an exception a caller cannot tell apart
    # from a verdict, which SECURITY.md rates High.
    try:
        fields = tuple(raw)
    except TypeError:
        raise TypeError(
            f"the native checker {native!r} returned {type(raw).__name__}, "
            f"expected a {len(_NATIVE_FIELDS)}-tuple "
            f"{_NATIVE_FIELDS}") from None
    if len(fields) != len(_NATIVE_FIELDS):
        raise ValueError(
            f"the native checker {native!r} returned {len(fields)} values, "
            f"expected {len(_NATIVE_FIELDS)}: {_NATIVE_FIELDS}. This usually "
            f"means it was built against a different version of dratify.")
    (ok, reason, nsteps, rup, rat, dels, ignored, resolvents, failed_step,
     reached_empty) = fields
    if ok and not reached_empty:
        raise ValueError(
            f"the native checker {native!r} reported a valid refutation "
            f"that never derived the empty clause. Those cannot both be true, "
            f"so its result is not trustworthy.")

    r = CheckResult()
    r.ok = ok
    r.reason = reason
    r.steps = nsteps
    r.rup_steps = rup
    r.rat_steps = rat
    r.deletions = dels
    r.ignored_deletions = ignored
    r.resolvents_checked = resolvents
    r.failed_step = failed_step
    r.reached_empty = reached_empty
    if failed_step > 0 and failed_step <= len(steps):
        r.failed_clause = tuple(steps[failed_step - 1][1])
    if lrat is not None:
        lrat.write(certificate)
    return r
