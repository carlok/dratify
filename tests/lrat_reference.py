# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Carlo Perassi. Licensed under the Apache License 2.0.
"""A strict LRAT checker for the tests, built to be obviously correct.

It reads the DIMACS text and the certificate text itself, holds clauses in a
dict of tuples, and shares no code with the package. Real LRAT checkers differ in
what they forgive: a hint that is already satisfied, hints after the conflict, a
missing candidate that happens to be a tautology, a unit clause that repeats its
literal. This one forgives nothing, so what passes here is within what each of them
accepts:

* additions are numbered from one past the formula's last clause, without a gap;
* a hint names a live clause that is unit at that moment, counting its literals and
  not only the different ones, and the last hint is falsified;
* a RAT line names every live clause with the pivot's negation, in order, and
  gives hints for each one unless the assumptions already satisfy it;
* a deletion names live clauses, and nothing follows the empty clause.
"""

from __future__ import annotations


class Rejected(Exception):
    """The certificate is wrong; the message says where."""


def read_cnf(text: str) -> list[tuple[int, ...]]:
    clauses, clause = [], []
    for line in text.split("\n"):
        if line[:1] in ("c", "p"):
            continue
        for d in map(int, line.split()):
            if d:
                clause.append(d)
            else:
                clauses.append(tuple(clause))
                clause = []
    assert not clause, "the test's own DIMACS text ends inside a clause"
    return clauses


def follow(db: dict[int, tuple[int, ...]], false: set[int],
           hints: list[int]) -> bool:
    """Unit-propagate along ``hints``, extending ``false``. True on a conflict."""
    for at, hint in enumerate(hints, 1):
        if hint not in db:
            raise Rejected(f"hint {hint} names no live clause")
        free = [l for l in db[hint] if l not in false]
        if not free:
            if at != len(hints):
                raise Rejected(f"hints go on after the conflict in {hint}")
            return True
        if len(free) > 1:
            raise Rejected(f"hint {hint} is not unit: {sorted(free)} are free")
        lit = free.pop()
        if -lit in false:
            raise Rejected(f"hint {hint} is already satisfied")
        false.add(-lit)
    return False


def check_line(db: dict[int, tuple[int, ...]], clause: list[int],
               hints: list[int]) -> None:
    false = set(clause)
    if len(false) != len(clause) or any(-l in false for l in clause):
        raise Rejected("repeated or complementary literals")
    cut = next((i for i, h in enumerate(hints) if h < 0), len(hints))
    if follow(db, false, hints[:cut]):
        if cut != len(hints):
            raise Rejected("candidates listed after the conflict")
        return
    if cut:
        raise Rejected("hints that end in no conflict")
    if not clause:
        raise Rejected("the empty clause was not derived")
    groups: list[tuple[int, list[int]]] = []
    for h in hints[cut:]:
        if h < 0:
            groups.append((-h, []))
        else:
            groups[-1][1].append(h)
    neg = -clause[0]
    want = [i for i in sorted(db) if neg in db[i]]
    if [i for i, _ in groups] != want:
        raise Rejected(f"candidates {[i for i, _ in groups]}, not {want}")
    for i, hs in groups:
        rest = {l for l in db[i] if l != neg}
        if any(-l in false for l in rest):
            if hs:
                raise Rejected(f"needless hints for candidate {i}")
        elif not follow(db, false | rest, hs):
            raise Rejected(f"no conflict for candidate {i}")


def check(cnf: str, lrat: str) -> bool:
    """True when ``lrat`` derives the empty clause from ``cnf``.

    False when every line holds and none is the empty clause. A line that does
    not hold raises :class:`Rejected`.
    """
    db = dict(enumerate(read_cnf(cnf), 1))
    last = len(db)
    done = False
    if lrat and not lrat.endswith("\n"):
        raise Rejected("the last line has no newline")
    for number, line in enumerate(lrat.split("\n")[:-1], 1):
        try:
            if done:
                raise Rejected("a line follows the empty clause")
            tokens = line.split(" ")
            if tokens[1:2] == ["d"]:
                ids = [int(t) for t in tokens[2:]]
                if int(tokens[0]) != last or ids[-1:] != [0] or len(ids) < 2:
                    raise Rejected("malformed deletion")
                for i in ids[:-1]:
                    if i not in db:
                        raise Rejected(f"{i} is not there to delete")
                    del db[i]
                continue
            nums = [int(t) for t in tokens]
            if nums[0] != last + 1:
                raise Rejected(f"numbered {nums[0]}, not {last + 1}")
            if nums.count(0) != 2 or nums[-1] != 0:
                raise Rejected("malformed addition")
            end = nums.index(0)
            clause, hints = nums[1:end], nums[end + 1:-1]
            check_line(db, clause, hints)
            last += 1
            db[last] = tuple(clause)
            done = not clause
        except Rejected as e:
            raise Rejected(f"line {number}, {line!r}: {e}") from None
    return done
