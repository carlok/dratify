# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Carlo Perassi. Licensed under the Apache License 2.0.
"""LRAT output: what the checker found, written so that others can check it.

A DRAT line says which clause was added. An LRAT line also says which clauses
prove it, in order, so its checker searches for nothing, and checkers that
simple have been verified in a proof assistant. A certificate that they refuse is
useless however right the verdict was, so every one here goes through
`tests/lrat_reference.py`, which is stricter than they are.
"""

from __future__ import annotations

import io
import pathlib
import random
import tempfile
import unittest

from dratify import (CNF, CheckResult, DRATChecker, check_proof, parse_dimacs,
                     parse_proof, register_native)
from dratify.lits import from_dimacs

try:
    from tests import lrat_reference as reference
except ImportError:            # discover -s tests, and tests/coverage_report.py,
    import lrat_reference as reference      # put tests/ itself on the path

try:
    import cdclkit_native as native
except ImportError:
    native = None

HERE = pathlib.Path(__file__).resolve().parent

#: Every clause over 1 and 2. Nothing is unit, so nothing is decided at once.
SQUARE = "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n"


def certify(cnf: str, proof: str, **options) -> tuple[CheckResult, str]:
    out = io.StringIO()
    result = check_proof(parse_dimacs(cnf), proof, lrat=out, **options)
    return result, out.getvalue()


def fields(result: CheckResult) -> dict:
    return {name: getattr(result, name) for name in CheckResult.__slots__}


class TestTheFormat(unittest.TestCase):
    """Cases with exactly one right answer, so the text itself is pinned."""

    def test_a_contradiction_in_the_input(self):
        r, lrat = certify("p cnf 1 2\n1 0\n-1 0\n", "0\n")
        self.assertTrue(r.ok)
        self.assertEqual(lrat, "3 0 1 2 0\n")

    def test_an_empty_clause_in_the_input(self):
        r, lrat = certify("p cnf 1 2\n1 0\n0\n", "0\n")
        self.assertTrue(r.ok)
        self.assertEqual(lrat, "3 0 2 0\n")

    def test_a_rat_line_names_the_candidates(self):
        # (-1 -2) resolves with (1 2) on 1 into a tautology: named, no hints
        _, lrat = certify("p cnf 2 1\n1 2 0\n", "-1 -2 0\n")
        self.assertEqual(lrat, "2 -1 -2 0 -1 0\n")

    def test_a_rat_line_with_no_candidates(self):
        _, lrat = certify("p cnf 2 1\n1 2 0\n", "3 1 0\n")
        self.assertEqual(lrat, "2 3 1 0 0\n")

    def test_a_deletion_names_the_clause_by_number(self):
        _, lrat = certify(SQUARE, "d 2 -1 0\n")
        self.assertEqual(lrat, "4 d 3 0\n")


class TestTheCertificateHolds(unittest.TestCase):
    def accepted(self, cnf: str, proof: str, **options) -> str:
        """``proof`` is a refutation, and so is its certificate."""
        r, lrat = certify(cnf, proof, **options)
        self.assertTrue(r.ok, r.reason)
        self.assertTrue(reference.check(cnf, lrat), "never reaches the empty clause")
        return lrat

    def holds(self, cnf: str, proof: str, **options) -> str:
        """Every step of ``proof`` passes without refuting anything."""
        r, lrat = certify(cnf, proof, **options)
        self.assertEqual(r.failed_step, -1, r.reason)
        self.assertFalse(r.ok)
        self.assertFalse(reference.check(cnf, lrat))
        return lrat

    def test_a_small_refutation(self):
        self.accepted(SQUARE, "1 0\n0\n")

    def test_a_solver_proof(self):
        self.accepted((HERE / "php32.cnf").read_text(),
                      (HERE / "php32.drat").read_text())

    def test_the_input_refuted_by_propagation_alone(self):
        self.accepted("p cnf 4 5\n1 0\n-1 2 0\n-2 3 0\n-3 -1 4 0\n-4 -2 0\n", "0\n")

    def test_hints_come_in_the_order_they_are_needed(self):
        # 4 needs 2 and 3, 3 needs 2, and the clauses are listed backwards
        self.accepted("p cnf 5 6\n-4 5 0\n-4 -5 0\n-2 -3 4 0\n-2 3 0\n1 2 0\n-1 2 0\n",
                      "2 0\n0\n")

    def test_a_lemma_true_at_the_root(self):
        self.holds("p cnf 3 2\n1 0\n-1 2 0\n", "3 2 0\n")

    def test_a_lemma_unit_at_the_root_and_what_follows_from_it(self):
        # tests/test_root_units.py: with 1 and 2 false, (1 2 3) makes 3 true
        cnf = ("p cnf 7 7\n-1 0\n-2 0\n1 2 3 4 0\n1 2 3 -4 0\n-3 5 0\n"
               "-3 -5 6 0\n-6 7 0\n")
        self.holds(cnf, "1 2 3 0\n6 0\n7 4 0\n")

    def test_a_long_root_chain_is_not_repeated_in_every_line(self):
        n = 60
        cnf = f"p cnf {n + 2} {n + 2}\n1 0\n" + "".join(
            f"-{v} {v + 1} 0\n" for v in range(1, n)) + (
            f"-{n} {n + 1} {n + 2} 0\n-{n} {n + 1} -{n + 2} 0\n")
        lrat = self.holds(cnf, f"{n + 1} 0\n" + f"{n + 1} {n + 2} 0\n" * 5)
        self.assertLess(max(len(ln.split()) for ln in lrat.splitlines()), 10)

    def test_a_rat_step_whose_candidates_need_hints(self):
        # (-1 3) on -1: against (1 2) it needs (2 3 4) and (2 3 -4)
        cnf = "p cnf 4 3\n1 2 0\n2 3 4 0\n2 3 -4 0\n"
        lrat = self.holds(cnf, "-1 3 0\n")
        self.assertIn(" -1 ", lrat)

    def test_a_definition_by_extended_resolution(self):
        self.holds("p cnf 2 1\n1 2 0\n", "3 -1 -2 0\n-3 1 0\n-3 2 0\n")

    def test_rat_candidates_leave_out_what_was_deleted(self):
        cnf = "p cnf 3 2\n1 2 0\n1 3 0\n"
        self.assertFalse(certify(cnf, "-1 3 0\n")[0].rat_steps)
        self.holds(cnf, "d 1 2 0\n-1 -3 0\n")

    def test_a_deleted_lemma(self):
        lrat = self.accepted(SQUARE, "1 2 3 0\nd 3 2 1 0\n1 0\n0\n")
        self.assertIn("\n5 d 5 0\n", lrat)

    def test_one_of_two_equal_clauses_deleted(self):
        self.accepted("p cnf 2 5\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n2 1 0\n",
                      "d 1 2 0\n1 0\n0\n")

    def test_an_ignored_deletion_leaves_no_line(self):
        # the reason for 2, an absent clause, and a unit clause
        cnf = "p cnf 3 2\n1 0\n-1 2 0\n"
        self.assertEqual(self.holds(cnf, "d -1 2 0\nd 2 3 0\nd 1 0\n")
                         .count(" d "), 0)

    def test_with_deletions_switched_off(self):
        lrat = self.accepted(SQUARE, "d 1 2 0\n1 0\n0\n", apply_deletions=False)
        self.assertNotIn(" d ", lrat)

    def test_a_repeated_literal_in_a_lemma(self):
        self.accepted(SQUARE, "1 1 0\n0\n")
        self.holds("p cnf 2 1\n1 2 0\n", "-1 -2 -1 0\n")

    def test_steps_after_the_conflict(self):
        """Refuted once (1) is in, and then the proof goes on.

        Nothing written after that belongs in the certificate. The checker still
        stores the lemmas, and (-1), false at the root, must not pass for the
        clause that ended it.
        """
        want = self.accepted(SQUARE, "1 0\n0\n")
        for more in ("2 0\n", "-1 0\n", "-7 0\n", "d 1 2 0\n", "-2 -1 0\n",
                     "7 0\n-1 -7 0\n"):
            with self.subTest(more):
                self.assertEqual(self.accepted(SQUARE, f"1 0\n{more}0\n"), want)


class TestTautologies(unittest.TestCase):
    """True whatever the assignment, and trouble for whoever counts clauses.

    LRAT refers to a clause by its place in the file. `parse_dimacs` leaves
    tautologies out, so the places have to be counted as the file has them. And a
    checker may ask a RAT line about one, so they are deleted first.
    """

    CNF = ("c a tautology first, between and last\np cnf 3 7\n1 -1 0\n1 2 0\n"
           "1 -2 0\n3 -1 -3 0\n-1 2 0\n-1 -2 0\n2 -2 1 0\n")

    def test_the_numbers_are_those_of_the_file(self):
        r, lrat = certify(self.CNF, "1 0\n0\n")
        self.assertTrue(r.ok)
        self.assertTrue(reference.check(self.CNF, lrat))
        self.assertTrue(lrat.startswith("7 d 1 4 7 0\n"), lrat)

    def test_a_copy_keeps_the_numbers(self):
        out = io.StringIO()
        check_proof(parse_dimacs(self.CNF).copy(), "1 0\n0\n", lrat=out)
        self.assertTrue(reference.check(self.CNF, out.getvalue()))

    def test_a_rat_line_does_not_name_one(self):
        cnf = "p cnf 2 2\n1 -1 0\n1 2 0\n"
        _, lrat = certify(cnf, "-1 -2 0\n")
        self.assertEqual(lrat, "2 d 1 0\n3 -1 -2 0 -2 0\n")
        self.assertFalse(reference.check(cnf, lrat))

    def test_one_written_into_the_clauses_directly(self):
        # (1 -1 3) is a candidate to this checker, and (-3) answers for it
        f = CNF()
        f.clauses += [(0, 1, 4), (0, 2)]
        out = io.StringIO()
        check_proof(f, "-1 -2 -3 0\n", lrat=out)
        self.assertEqual(out.getvalue(), "2 d 1 0\n3 -1 -2 -3 0 -2 0\n")
        self.assertFalse(reference.check(f.to_dimacs(), out.getvalue()))

    def test_one_refused_by_add_was_never_in_a_file(self):
        f = CNF()
        self.assertFalse(f.add_dimacs([1, -1]))
        for clause in ([1, 2], [1, -2], [-1, 2], [-1, -2]):
            f.add_dimacs(clause)
        out = io.StringIO()
        self.assertTrue(check_proof(f, "1 0\n0\n", lrat=out).ok)
        self.assertTrue(reference.check(f.to_dimacs(), out.getvalue()))

    def test_as_a_lemma(self):
        cnf = "p cnf 3 1\n1 2 0\n"
        _, lrat = certify(cnf, "1 3 -1 0\n-1 -2 -3 0\nd 3 1 -1 0\n-3 0\n")
        self.assertEqual(lrat, "2 -1 -2 -3 0 -1 0\n3 -3 0 0\n")
        self.assertFalse(reference.check(cnf, lrat))


class TestRepeatedLiterals(unittest.TestCase):
    """`1 1 0` is the clause (1), and a checker may count two literals in it.

    The first line for such a clause gives it without the repetition, which every
    checker accepts, and the original goes.
    """

    def test_in_a_unit_clause(self):
        r, lrat = certify("p cnf 1 2\n1 1 0\n-1 0\n", "0\n")
        self.assertTrue(r.ok)
        self.assertEqual(lrat, "3 1 0 1 0\n3 d 1 0\n4 0 3 2 0\n")

    def test_among_tautologies(self):
        cnf = "p cnf 2 6\n1 -1 0\n2 1 2 0\n1 -2 0\n-1 2 0\n-2 -1 -1 -2 0\n2 2 -2 0\n"
        r, lrat = certify(cnf, "1 0\n0\n")
        self.assertTrue(r.ok)
        self.assertTrue(lrat.startswith(
            "7 2 1 0 2 0\n8 -2 -1 0 5 0\n8 d 1 2 5 6 0\n"), lrat)
        self.assertTrue(reference.check(cnf, lrat))

    def test_among_the_candidates_of_a_rat_line(self):
        """Which go by number, and the clause has a new one."""
        cnf = "p cnf 3 2\n1 2 1 0\n1 3 0\n"
        _, lrat = certify(cnf, "-1 -2 -3 0\n")
        self.assertEqual(lrat, "3 1 2 0 1 0\n3 d 1 0\n4 -1 -2 -3 0 -2 -3 0\n")
        self.assertFalse(reference.check(cnf, lrat))

    def test_written_into_the_clauses_directly(self):
        f = CNF()
        f.clauses += [(2, 0, 2), (0, 3), (1, 2), (1, 3, 1)]
        out = io.StringIO()
        self.assertTrue(check_proof(f, "1 0\n0\n", lrat=out).ok)
        self.assertTrue(reference.check(f.to_dimacs(), out.getvalue()))


class TestWhichText(unittest.TestCase):
    """LRAT goes by a clause's place in a file, so which file has to be clear.

    It is the text the formula was parsed from, until the formula changes. From
    then on it is what `save` writes, where a clause can have another place.
    """

    CNF = ("p cnf 3 8\n1 -1 0\n1 2 0\n1 -2 1 0\n3 -1 -3 0\n-1 2 0\n-1 -2 0\n"
           "2 -2 1 0\n2 3 0\n")

    def judged(self, f: CNF, text: str) -> bool:
        out = io.StringIO()
        r = check_proof(f, "1 0\n0\n", lrat=out)
        self.assertEqual(reference.check(text, out.getvalue()), r.ok)
        return r.ok

    def test_the_text_it_was_parsed_from(self):
        f = parse_dimacs(self.CNF)
        self.assertTrue(self.judged(f, self.CNF))
        self.assertTrue(self.judged(f.copy(), self.CNF))

    def test_what_save_writes_once_it_has_changed(self):
        changes = {
            "added": lambda f: f.add_dimacs([-1, 3]),
            "written first": lambda f: f.clauses.insert(0, (1, 5)),
            "taken away": lambda f: f.clauses.pop(),
            "in another order": lambda f: f.clauses.reverse(),
            "exchanged": lambda f: f.clauses.__setitem__(-1, (5,)),
        }
        for name, change in changes.items():
            for copy in (False, True):
                with self.subTest(name, copy=copy):
                    f = parse_dimacs(self.CNF)
                    change(f)
                    f = f.copy() if copy else f
                    self.assertTrue(self.judged(f, f.to_dimacs()))

    def test_a_change_to_a_copy_only(self):
        f = parse_dimacs(self.CNF)
        g = f.copy()
        g.add_dimacs([-1, 3])
        self.assertTrue(self.judged(f, self.CNF))
        self.assertTrue(self.judged(g, g.to_dimacs()))

    def test_a_formula_pickled_by_an_older_version(self):
        """Which had no such slot, and `copy` works on it as it did."""
        f = parse_dimacs(self.CNF)
        del f._parsed
        for g in (f, f.copy()):
            self.assertTrue(self.judged(g, g.to_dimacs()))


class TestAProofThatFails(unittest.TestCase):
    def test_a_rejected_step(self):
        r, lrat = certify("p cnf 3 1\n1 2 0\n", "-1 -2 0\n-1 3 0\n0\n")
        self.assertEqual(r.failed_step, 2)
        self.assertFalse(reference.check("p cnf 3 1\n1 2 0\n", lrat))

    def test_an_empty_clause_never_written(self):
        """`ok` is False without the proof's own `0`, and the certificate agrees."""
        r, lrat = certify(SQUARE, "1 0\n")
        self.assertFalse(r.ok)
        self.assertFalse(reference.check(SQUARE, lrat))

    def test_malformed_input_writes_nothing(self):
        out = io.StringIO()
        with self.assertRaises(ValueError):
            check_proof(parse_dimacs(SQUARE), [("a", (-1,))], lrat=out)
        self.assertEqual(out.getvalue(), "")


class TestWhereItGoes(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = pathlib.Path(tmp.name) / "proof.lrat"

    def test_a_path(self):
        want = certify(SQUARE, "1 0\n0\n")[1]
        for path in (self.path, str(self.path)):
            with self.subTest(type(path).__name__):
                check_proof(parse_dimacs(SQUARE), "1 0\n0\n", lrat=path)
                self.assertEqual(self.path.read_bytes(), want.encode("ascii"))
                self.path.unlink()

    def test_a_path_is_left_alone_when_the_input_is_malformed(self):
        self.path.write_text("precious")
        with self.assertRaises(ValueError):
            check_proof(parse_dimacs(SQUARE), "1 x 0\n", lrat=self.path)
        with self.assertRaises(ValueError):
            check_proof(parse_dimacs(SQUARE), [("a", (-1,))], lrat=self.path)
        self.assertEqual(self.path.read_text(), "precious")

    def test_a_stream_stays_open(self):
        out = io.StringIO("")
        check_proof(parse_dimacs(SQUARE), "1 0\n0\n", lrat=out)
        self.assertFalse(out.closed)

    def test_a_checker_driven_by_hand(self):
        out = io.StringIO()
        checker = DRATChecker(parse_dimacs(SQUARE), lrat=out)
        for kind, lits in parse_proof("1 0\n0\n"):
            self.assertTrue(checker.check_step(kind, lits))
        self.assertTrue(reference.check(SQUARE, out.getvalue()))
        self.assertTrue(checker.check([]).ok)
        self.assertTrue(checker.check([]).ok)
        self.assertTrue(reference.check(SQUARE, out.getvalue()), "written once")

    def test_nothing_goes_on_after_a_line_that_was_not_written(self):
        """Its step is half done: the clause may be missing, and so is the line."""
        class Full(io.StringIO):
            def write(self, text):
                if self.tell() >= room:
                    raise OSError("no space left")
                return super().write(text)

        steps = parse_proof("1 0\n0\n")
        for room in (0, 1):                 # for (1), and for the empty clause
            with self.subTest(room=room):
                checker = DRATChecker(parse_dimacs(SQUARE), lrat=Full())
                with self.assertRaises(OSError):
                    for kind, lits in steps:
                        checker.check_step(kind, lits)
                for more in (lambda: checker.check_step("a", ()),
                             lambda: checker.check([])):
                    with self.assertRaisesRegex(RuntimeError, "LRAT line"):
                        more()

    def test_a_checker_of_an_input_that_is_refuted_already(self):
        cnf = "p cnf 1 2\n1 0\n-1 0\n"
        out = io.StringIO()
        checker = DRATChecker(parse_dimacs(cnf), lrat=out)
        self.assertEqual(out.getvalue(), "")
        self.assertTrue(checker.check([]).ok)
        self.assertTrue(checker.check([]).ok)
        self.assertTrue(reference.check(cnf, out.getvalue()), "written once")


class TestEngines(unittest.TestCase):
    class Old:
        """Stands in for a native checker that writes no LRAT."""

        @staticmethod
        def check_proof(*args):
            raise AssertionError("the native checker was asked")

    class New(Old):
        """And for one that does."""

        fields = (True, "it said so", 1, 1, 0, 0, 0, 0, -1, True)
        returns = fields, "a certificate\n"

        @classmethod
        def check_proof_lrat(cls, *args):
            cls.asked = args
            return cls.returns

    def setUp(self):
        register_native(self.Old)
        self.addCleanup(register_native, None)

    def test_auto_takes_the_python_checker_when_native_cannot(self):
        r, lrat = certify(SQUARE, "1 0\n0\n")
        self.assertTrue(r.ok)
        self.assertTrue(reference.check(SQUARE, lrat))

    def test_native_is_refused_when_it_cannot(self):
        with self.assertRaisesRegex(ValueError, "does not write LRAT"):
            certify(SQUARE, "1 0\n0\n", engine="native")

    def test_native_without_a_native_checker(self):
        register_native(None)
        with self.assertRaisesRegex(RuntimeError, "native"):
            certify(SQUARE, "1 0\n0\n", engine="native")

    def test_a_native_checker_that_can_is_asked(self):
        register_native(self.New)
        for engine in ("auto", "native"):
            with self.subTest(engine):
                r, lrat = certify("p cnf 2 3\n2 -2 0\n1 0\n1 1 0\n", "d 1 0\n",
                                  engine=engine, check_rat=False)
                self.assertEqual((r.reason, lrat), ("it said so", "a certificate\n"))
                # variables, clauses, the places of those left out and of those
                # that repeat a literal, steps, options
                self.assertEqual(self.New.asked, (1, [[0], [0]], [1], [3],
                                                  [(True, [0])], False, True))

    def test_what_a_native_checker_returns_is_checked(self):
        fields = self.New.fields
        pair = "expected a result and an LRAT certificate"
        for returns, why in ((None, pair), (fields, pair), ((fields,), pair),
                             ((fields, None), pair), ((fields, b"1 0\n"), pair),
                             ((fields, "", ""), pair), ((fields[:-1], ""), "9 values")):
            class Wrong(self.New):
                pass
            Wrong.returns = returns
            register_native(Wrong)
            with self.subTest(returns), \
                    self.assertRaisesRegex((TypeError, ValueError), why):
                certify(SQUARE, "1 0\n0\n")

    def test_a_native_checker_with_another_signature(self):
        class Other(self.New):
            @staticmethod
            def check_proof_lrat(clauses):
                raise AssertionError("not reached")
        register_native(Other)
        with self.assertRaisesRegex(TypeError, "clauses, left_out, repeats, steps"):
            certify(SQUARE, "1 0\n0\n")

    def test_an_unknown_engine_is_still_unknown(self):
        with self.assertRaisesRegex(ValueError, "unknown checker engine"):
            certify(SQUARE, "1 0\n0\n", engine="rust")


class TestTheReference(unittest.TestCase):
    """If it accepted everything, nothing above would mean anything."""

    def test_no_hint_can_be_left_out(self):
        php = (HERE / "php32.cnf").read_text(), (HERE / "php32.drat").read_text()
        tried = 0
        for cnf, proof in (php, (SQUARE, "1 0\n0\n")):
            lines = certify(cnf, proof)[1].splitlines(keepends=True)
            for i, line in enumerate(lines):
                if " d " in line:
                    continue
                head, _, hints = line.partition(" 0 ")
                hints = hints.split()[:-1]
                for k in range(len(hints)):
                    less = " ".join([head, "0", *hints[:k], *hints[k + 1:], "0\n"])
                    with self.subTest(line=line, without=hints[k]):
                        with self.assertRaises(reference.Rejected):
                            reference.check(cnf, "".join(
                                [*lines[:i], less, *lines[i + 1:]]))
                        tried += 1
        self.assertGreater(tried, 15)

    def test_what_it_refuses(self):
        for lrat, why in (
                ("6 1 0 1 2 0\n", "numbered 6, not 5"),
                ("5 1 0 1 2 0", "no newline"),
                ("5 1 0 1 2\n", "malformed addition"),
                ("5 1 0 7 0\n", "7 names no live clause"),
                ("4 d 1 0\n5 1 0 1 2 0\n", "1 names no live clause"),
                ("5 1 0 1 3 0\n", "3 is not unit"),
                ("5 1 0 1 1 2 0\n", "1 is already satisfied"),
                ("5 1 0 1 2 3 0\n", "go on after the conflict"),
                ("5 1 0 0\n", r"candidates \[\], not \[3, 4\]"),
                ("5 1 0 1 0\n", "hints that end in no conflict"),
                ("5 3 1 0 1 0\n", "hints that end in no conflict"),
                ("5 1 0 1 2 -3 -4 0\n", "after the conflict"),
                ("5 1 0 -4 -3 0\n", r"candidates \[4, 3\], not \[3, 4\]"),
                ("5 1 0 -3 -4 0\n", "no conflict for candidate 3"),
                ("5 1 2 0 -3 1 -4 1 0\n", "needless hints for candidate 4"),
                ("5 1 1 0 1 2 0\n", "repeated"),
                ("5 1 -1 0 0\n", "complementary"),
                ("5 0 0\n", "the empty clause was not derived"),
                ("4 d 9 0\n", "9 is not there to delete"),
                ("4 d 0\n", "malformed deletion"),
                ("5 1 0 1 2 0\n6 0 5 3 4 0\n7 2 0 6 0\n", "follows the empty")):
            with self.subTest(lrat):
                with self.assertRaisesRegex(reference.Rejected, why):
                    reference.check(SQUARE, lrat)
        self.assertTrue(reference.check(SQUARE, "5 1 0 1 2 0\n6 0 5 3 4 0\n"))

    def test_it_counts_literals(self):
        """(1 1) is unit to a checker that keeps sets, and to no other."""
        cnf = "p cnf 1 2\n1 1 0\n-1 0\n"
        with self.assertRaisesRegex(reference.Rejected, "1 is not unit"):
            reference.check(cnf, "3 0 1 2 0\n")
        self.assertTrue(reference.check(cnf, "3 1 0 1 0\n4 0 3 2 0\n"))


class TestRandomProofs(unittest.TestCase):
    """Proofs grown a step at a time, keeping what the checker accepts."""

    @staticmethod
    def instance(rng: random.Random) -> tuple[str, list]:
        n = rng.randint(2, 6)

        def clause(size: int, top: int) -> list[int]:
            return [rng.choice((v, -v))
                    for v in rng.sample(range(1, top + 1), min(size, top))]

        rows = [clause(rng.choice((1, 2, 2, 3, 3, 3)), n)
                for _ in range(rng.randint(n, 5 * n))]
        for _ in range(rng.choice((0, 0, 1, 2))):          # tautologies
            v = rng.randint(1, n)
            rows.insert(rng.randint(0, len(rows)), [v, *clause(1, n), -v])
        for _ in range(rng.choice((0, 0, 1, 3))):          # a literal twice
            row = rng.choice(rows)
            row.insert(rng.randint(0, len(row)), rng.choice(row))
        cnf = f"p cnf {n} {len(rows)}\n" + "".join(
            " ".join(map(str, r)) + " 0\n" for r in rows)
        checker = DRATChecker(parse_dimacs(cnf))
        live, steps = [list(r) for r in rows], []
        for _ in range(rng.randint(5, 60)):
            if live and rng.random() < 0.3:
                step = ("d", rng.choice(live))
            else:
                lemma = clause(rng.choice((1, 1, 2, 2, 3)), n + 2)
                if rng.random() < 0.05:
                    lemma.append(rng.choice((lemma[0], -lemma[0])))
                step = ("a", lemma)
            step = (step[0], tuple(map(from_dimacs, step[1])))
            if checker.check_step(*step):
                steps.append(step)
                if step[0] == "a":
                    live.append(lemma)
        return cnf, steps + [("a", ())]

    def test_every_certificate_holds_and_no_verdict_changes(self):
        seen = {"refuted": 0, "not refuted": 0, "by RAT": 0, "with hints": 0,
                "deleted": 0}
        for seed in range(400):
            cnf, steps = self.instance(random.Random(seed))
            for check_rat, deletions in ((True, True), (True, False), (False, True)):
                options = {"check_rat": check_rat, "apply_deletions": deletions}
                with self.subTest(seed=seed, **options):
                    out = io.StringIO()
                    f = parse_dimacs(cnf)
                    r = check_proof(f, steps, lrat=out, **options)
                    plain = check_proof(f, steps, engine="python", **options)
                    self.assertEqual(fields(r), fields(plain))
                    lrat = out.getvalue()
                    self.assertEqual(reference.check(cnf, lrat), r.ok)
                    seen["refuted" if r.ok else "not refuted"] += 1
                    seen["by RAT"] += r.rat_steps
                    seen["deleted"] += " d " in lrat
                    seen["with hints"] += any(
                        int(a) < 0 < int(b) for ln in lrat.splitlines()
                        if " d " not in ln
                        for a, b in zip(*(lambda h: (h, h[1:]))(
                            ln.split(" 0 ", 1)[-1].split())))
        self.assertGreater(min(seen.values()), 50, seen)

    @unittest.skipIf(native is None,
                     "no native checker installed; CI installs cdclkit-native")
    @unittest.skipIf(native and not hasattr(native, "check_proof_lrat"),
                     "the native checker installed does not write LRAT")
    def test_both_engines_write_the_same_certificate(self):
        """Not only the verdict: the same clauses for the same reasons."""
        register_native(native)
        self.addCleanup(register_native, None)
        for seed in range(400):
            cnf, steps = self.instance(random.Random(seed))
            for check_rat, deletions in ((True, True), (True, False), (False, True)):
                options = {"check_rat": check_rat, "apply_deletions": deletions}
                with self.subTest(seed=seed, **options):
                    said = []
                    for engine in ("python", "native"):
                        out = io.StringIO()
                        r = check_proof(parse_dimacs(cnf), steps, engine=engine,
                                        lrat=out, **options)
                        said.append((fields(r), out.getvalue()))
                    self.assertEqual(*said)


if __name__ == "__main__":
    unittest.main()
