# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Carlo Perassi. Licensed under the Apache License 2.0.
"""LRAT certificates, written from what the checker finds.

A DRAT step gives a clause and leaves the reason for its checker to find. LRAT
(Cruz-Filipe, Heule, Hunt, Kaufmann and Schneider-Kamp, 2017) writes the reason
down. Every clause has a number, and an added clause is followed by the numbers
of the clauses that prove it, its hints::

    <number> <literals> 0 <hints> 0
    <number> d <numbers> 0

A checker for that never searches, which makes it small enough to verify in a
proof assistant. `cake_lpr` is one, and Lean's standard library has another. So
this is how a result from here reaches a checker whose own correctness is a
theorem. Nothing in this package has to be trusted then: the formula is read
from its own file, and a certificate that is wrong is refused.

The hints are the clauses that propagated, in the order they did, ending with
the one that was falsified. A step that holds by RAT lists each candidate as a
negative number, followed by the hints for that one.

What the certificate says and the proof does not:

* A literal that becomes true at the root gets a clause of its own, added when it
  does. Later hints name that clause and stop there. Following the reasons down
  to the formula instead would repeat the same chain in line after line.
* Input tautologies are deleted at the start, and tautologies among the steps
  are left out. Neither can prove anything, and checkers do not agree on whether
  a RAT step has to answer for one.
* An input clause that repeats a literal is replaced, also at the start, by one
  that does not. To Lean `1 1 0` is a unit clause. `cake_lpr` counts two literals.
* After the conflict nothing is added but the empty clause.
"""

from __future__ import annotations

from typing import TYPE_CHECKING, Iterable, Sequence, TextIO

from .cnf import CNF
from .lits import to_dimacs

if TYPE_CHECKING:
    from .proof import _Prop


class Certificate:
    """The LRAT side of a `DRATChecker`: it watches and writes, and decides nothing."""

    __slots__ = ("_out", "_prop", "_ids", "_unit", "_last", "_final", "_torn")

    def __init__(self, out: TextIO, prop: "_Prop", formula: CNF) -> None:
        self._out = out
        self._prop = prop
        #: number of each clause the propagator holds, by handle, or 0 if left out
        self._ids: list[int] = []
        #: literal true at the root -> number of the clause that is only that literal
        self._unit: dict[int, int] = {}
        #: hints for the empty clause, from the root conflict until they are written
        self._final: list[int] | None = None
        #: a line could not be written
        self._torn = False
        # Clauses go by their place in the text, which `clauses` does not show
        # where the parser left one out or took a repeated literal from it.
        void, repeats = map(set, formula._places())
        self._last = len(formula.clauses) + len(void)
        n = 0
        for clause in formula.clauses:
            n += 1
            while n in void:
                n += 1
            lits = dict.fromkeys(clause)
            if any(l ^ 1 in lits for l in lits):
                void.add(n)
                self._ids.append(0)
            elif n in repeats or len(lits) < len(clause):
                void.add(n)
                self._ids.append(self._add(lits, (n,)))
            else:
                self._ids.append(n)
        if void:
            self._delete(sorted(void))

    # -- lines --------------------------------------------------------------

    def _write(self, line: str) -> None:
        self._torn = True
        self._out.write(line + "\n")
        self._torn = False

    def _add(self, lits: Iterable[int], hints: Iterable[int]) -> int:
        self._last += 1
        line = [self._last, *map(to_dimacs, lits), 0, *hints, 0]
        self._write(" ".join(map(str, line)))
        return self._last

    def _delete(self, ids: Iterable[int]) -> None:
        self._write(f"{self._last} d {' '.join(map(str, ids))} 0")

    def whole(self) -> None:
        """Refuse to go on when a line could not be written.

        The certificate lacks it, and the step it was for was left half done, so
        the checker may lack the clause too.
        """
        if self._torn:
            raise RuntimeError("an LRAT line could not be written, and the check "
                               "it belongs to cannot go on")

    # -- what the checker tells ---------------------------------------------

    def hints(self, lits: Sequence[int], mark: int) -> list[int]:
        """Why taking every literal of ``lits`` false ends in a conflict.

        Asked while the conflict stands. ``mark`` is where the trail was before
        the assumptions, so what lies below it is true at the root.
        """
        prop, unit = self._prop, self._unit
        if prop.conflict < 0:       # one of `lits` is true at the root
            return [unit[l] for l in lits if l in unit][:1]
        used = [prop.conflict]
        need = set(prop.clause(prop.conflict))
        for true in reversed(prop.trail[mark:]):
            h = prop.reason[true >> 1]
            if true ^ 1 in need and h >= 0:         # -1 is an assumption
                used.append(h)
                need.update(prop.clause(h))
        need.difference_update(lits)
        return (sorted(unit[l ^ 1] for l in need if l ^ 1 in unit)
                + [self._ids[h] for h in reversed(used)])

    def lemma(self, lits: Sequence[int], hints: Sequence[int],
              candidates: Iterable[tuple[int, Sequence[int]]] = ()) -> None:
        """A step was accepted, and its clause is the next the propagator stores."""
        have = set(lits)
        if any(l ^ 1 in have for l in have):
            self._ids.append(0)
            return
        line = list(hints)
        for n, why in sorted((self._ids[h], why) for h, why in candidates):
            if n:
                line += (-n, *why)
        self._ids.append(self._add(lits, line))

    def root(self, conflict: bool) -> None:
        """The root assignment was brought up to date.

        Every literal newly true there gets a clause of its own. If it ended in a
        conflict, only the empty clause is left to prove, and its hints are worked
        out now: the checker goes on storing lemmas, which can replace what the
        propagator says about the conflict.
        """
        prop, unit = self._prop, self._unit
        if conflict:
            self._final = self.hints((), len(unit))
            return
        for true in prop.trail[len(unit):]:
            h = prop.reason[true >> 1]
            rest = [l for l in prop.clause(h) if l != true]
            unit[true] = self._ids[h] if not rest else self._add(
                (true,), [*(unit[l ^ 1] for l in rest), self._ids[h]])

    def deleted(self, h: int) -> None:
        if self._ids[h]:
            self._delete((self._ids[h],))

    def seal(self) -> None:
        """The proof is accepted: add the empty clause, once."""
        if self._final is not None:
            self._add((), self._final)
            self._final = None
