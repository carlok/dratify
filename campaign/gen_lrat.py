# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Carlo Perassi. Licensed under the Apache License 2.0.
"""Soundness campaign, the LRAT corner of dratify.

    python -m campaign.gen_lrat                      # the reported run
    python -m campaign.gen_lrat --self-test          # does the harness catch anything?
    python -m campaign.gen_lrat --lean "lean +leanprover/lean4:v4.37.1"

Aimed at the certificate that ``check_proof(..., lrat=)`` writes: the numbers of
clauses when the parser dropped tautologies, clauses that repeat a literal, facts
that hold at the root, RAT steps with candidates that need hints, are satisfied or
were deleted, variables the formula does not have, and proofs that stop short or
fail.

Two judges read every certificate with the formula's text, and neither shares code
with dratify. ``tests/lrat_reference.py`` is strict: a hint too many is an error,
and so is a unit clause that has its literal twice.
``LRAT.check`` in Lean's standard library (``lrat_referee.lean``) is verified, so
its yes is a theorem. Both must accept the certificate of every proof dratify
accepts. When dratify says no, the certificate must hold up to where it ends, and
refute nothing. Writing one must not change any field of the result. The native
checker, when it can write certificates, must give the same result and the same text.

A judge that does not run makes the run exit 1, as a category at zero does. A native
checker that is missing or too old is only reported.
"""

from __future__ import annotations

import argparse
import collections
import io
import json
import pathlib
import random
import shlex
import subprocess
import sys
import tempfile
import time
from unittest import mock

from dratify import DRATChecker, check_proof, parse_dimacs, proof, register_native
from dratify.lits import from_dimacs
from dratify.lrat import Certificate
from tests import lrat_reference

try:
    import cdclkit_native
    NATIVE = hasattr(cdclkit_native, "check_proof_lrat")
except ImportError:
    NATIVE = False

HERE = pathlib.Path(__file__).resolve().parent
RESULTS = HERE / "results" / "lrat.json"
DEFAULT_SEED = 20261228
DEFAULT_INSTANCES = 6000
SELF_TEST_INSTANCES = 600

#: Each must be above zero or the run fails: a generator that never reaches its
#: corner reads as evidence and is not.
REQUIRED = (
    "refuted",
    "refuted_with_rat",
    "refuted_by_propagation_alone",
    "not_refuted",
    "failed_step",
    "formula_with_tautologies",
    "formula_with_repeated_literals",
    "variable_not_in_the_formula",
    "deletions_ignored",
    "lines_add",
    "lines_delete",
    "lines_rat",
    "rat_without_candidates",
    "rat_candidate_with_hints",
    "rat_candidate_satisfied",
    "lean_unsat",
    "lean_rejected",
)

NOT_CHECKED = [
    "cake_lpr and lrat-check: neither is installed here.",
    "Lean before 4.35, whose standard library has another checker.",
    "proofs from real solvers: every proof here is generated, over at most 13 "
    "variables.",
    "formulas built in Python and written with write_dimacs. The tests cover those.",
    "whether dratify's verdict is right, which the other corners ask. A yes from "
    "Lean settles it for the refutations here.",
]


# -- instances ---------------------------------------------------------------

def grow(rng):
    """A formula as text, and a proof grown from steps the checker accepts."""
    n = rng.randint(2, 9)
    top = n + rng.choice((0, 1, 2, 4))          # variables only the proof has

    def clause(size, lo=1, hi=n):
        size = min(size, hi - lo + 1)
        return [rng.choice((v, -v)) for v in rng.sample(range(lo, hi + 1), size)]

    hard = rng.random() < 0.75      # few short clauses, so that it takes a proof
    if hard:
        rows = [clause(rng.choice((2, 3, 3, 3, 3, 4)))
                for _ in range(rng.randint(5 * n, 9 * n))]
    else:
        rows = [clause(rng.choice((1, 2, 2, 3, 3, 3, 4)))
                for _ in range(rng.randint(n, 6 * n))]
    for _ in range(rng.choice((0, 0, 0, 1, 2))):
        v = rng.randint(1, n)
        rows.insert(rng.randint(0, len(rows)), [v, *clause(1), -v])
    for _ in range(rng.choice((0, 0, 0, 1, 2, 5))):
        row = rng.choice(rows)
        row.insert(rng.randint(0, len(row)), rng.choice(row))
    cnf = f"p cnf {n} {len(rows)}\n" + "".join(
        " ".join(map(str, r)) + " 0\n" for r in rows)

    checker = DRATChecker(parse_dimacs(cnf))
    live, steps = list(rows), []

    def take(op, lits):
        step = (op, tuple(map(from_dimacs, lits)))
        if checker.check_step(*step):
            steps.append(step)
            if op == "a":
                live.append(lits)

    # First what only RAT allows, and deletions, which make room for it.
    for _ in range(rng.choice((0, 200, 400)) if hard else 0):
        if checker._root_conflict:
            break
        if rng.random() < 0.15:
            take("d", rng.choice(live))
            continue
        lits = clause(rng.choice((2, 3, 3, 4, 5)), 1, top)
        inner = list(map(from_dimacs, lits))
        checker._grow(inner)
        if not checker._is_rup(inner):
            take("a", lits)
    # Then anything, until the formula is refuted.
    for _ in range(300):
        if checker._root_conflict:
            break
        x = rng.random()
        if x < 0.25:
            take("d", rng.choice(live))
        elif x < 0.35 and top > n:              # v <-> a & b, or part of it
            v = rng.randint(n + 1, top)
            take("a", rng.choice(([v, *clause(2)], [-v, *clause(1)])))
        else:
            take("a", clause(rng.choice((1, 2, 2, 3, 3)), 1, top))
    if rng.random() < 0.1:                      # a step nobody checked
        steps.insert(rng.randint(0, len(steps)),
                     ("a", tuple(map(from_dimacs, clause(rng.choice((1, 2)))))))
    if rng.random() < 0.95:
        steps.append(("a", ()))
    return cnf, steps


def fields(result):
    return [getattr(result, k) for k in type(result).__slots__]


def tally(cnt, cnf, steps, result, lrat):
    formula = parse_dimacs(cnf)
    top = formula.nvars
    cnt["steps"] += result.steps
    cnt["refuted" if result.ok else "not_refuted"] += 1
    cnt["refuted_with_rat"] += result.ok and result.rat_steps > 0
    cnt["refuted_by_propagation_alone"] += result.ok and not result.steps
    cnt["failed_step"] += result.failed_step != -1
    cnt["formula_with_tautologies"] += cnf.count("\n") - 1 > len(formula.clauses)
    cnt["formula_with_repeated_literals"] += any(
        len(set(row)) < len(row) for row in map(str.split, cnf.splitlines()[1:]))
    cnt["variable_not_in_the_formula"] += any(
        l >> 1 >= top for _, lits in steps[:result.steps] for l in lits)
    cnt["deletions_ignored"] += result.ignored_deletions
    for line in lrat.splitlines():
        tokens = line.split()
        if tokens[1] == "d":
            cnt["lines_delete"] += 1
            continue
        cnt["lines_add"] += 1
        end = tokens.index("0")
        hints = list(map(int, tokens[end + 1:]))
        cnt["rat_without_candidates"] += end > 1 and hints == [0]
        cnt["lines_rat"] += any(h < 0 for h in hints)
        for h, following in zip(hints, hints[1:]):
            if h < 0:
                cnt["rat_candidate_with_hints" if following > 0
                    else "rat_candidate_satisfied"] += 1


# -- judges ------------------------------------------------------------------

def strict(cnf, lrat):
    try:
        return "refuted" if lrat_reference.check(cnf, lrat) else "not refuted"
    except lrat_reference.Rejected as why:
        return f"wrong: {why}"


def ask_lean(command, pairs):
    """What `LRAT.check` says about each pair of texts, or None if it did not run."""
    with tempfile.TemporaryDirectory() as where:
        where = pathlib.Path(where)
        names = []
        for i, (cnf, lrat) in enumerate(pairs):
            (where / f"{i}.cnf").write_text(cnf)
            (where / f"{i}.lrat").write_text(lrat)
            names.append(f"{where / str(i)}.cnf\t{where / str(i)}.lrat\n")
        (where / "list").write_text("".join(names))
        try:
            run = subprocess.run(
                [*shlex.split(command), "--run", str(HERE / "lrat_referee.lean"),
                 str(where / "list")], capture_output=True, text=True)
        except OSError as why:
            print(f"cannot run Lean: {why}", file=sys.stderr)
            return None
    answers = [line.split("\t")[0] for line in run.stdout.splitlines()]
    if run.returncode or len(answers) != len(pairs):
        print(f"Lean failed: {(run.stderr or run.stdout)[:400]}", file=sys.stderr)
        return None
    return answers


# -- the run -----------------------------------------------------------------

def run(seed, instances, lean, certificate=Certificate):
    """Returns the counts, and for each kind of mismatch its smallest example."""
    cnt, found, cases = collections.Counter(), collections.defaultdict(list), []
    for i in range(instances):
        rng = random.Random(f"{seed}-{i}")
        cnf, steps = grow(rng)
        out = io.StringIO()
        with mock.patch.object(proof, "Certificate", certificate):
            result = check_proof(parse_dimacs(cnf), steps, engine="python", lrat=out)
        lrat = out.getvalue()
        plain = check_proof(parse_dimacs(cnf), steps, engine="python")
        if fields(result) != fields(plain):
            found["the result changes"].append((i, cnf, lrat))
        if NATIVE and certificate is Certificate:
            other = io.StringIO()
            twin = check_proof(parse_dimacs(cnf), steps, engine="native", lrat=other)
            cnt["native_certificates"] += 1
            if (fields(twin), other.getvalue()) != (fields(result), lrat):
                found["native differs"].append((i, cnf, other.getvalue()))
        tally(cnt, cnf, steps, result, lrat)
        said = strict(cnf, lrat)
        if said != ("refuted" if result.ok else "not refuted"):
            found[f"strict, ok={result.ok}: {said.split(':')[0]}"].append((i, cnf, lrat))
        if lrat:
            cases.append((i, cnf, lrat, result.ok))
        else:       # it claims nothing, and Lean's parser takes no empty file
            cnt["empty_certificates"] += 1
    answers = ask_lean(lean, [c[1:3] for c in cases]) if cases else []
    for (i, cnf, lrat, ok), said in zip(cases, answers or ()):
        cnt[f"lean_{said.split()[0].lower()}"] += 1
        if said != ("UNSAT" if ok else "REJECTED"):
            found[f"lean, ok={ok}: {said}"].append((i, cnf, lrat))
    zero = [c for c in REQUIRED if not cnt[c]]
    return cnt, found, zero


# -- self-test ---------------------------------------------------------------

def stubs():
    """Certificates with one mistake each, all of which both judges must notice.

    One is for the strict judge alone, as Lean keeps the literals of a clause as a
    set. It is the one for the checkers that do not.
    """

    class CountsWhatWasKept(Certificate):
        """Numbers the clauses dratify holds, not those of the file."""
        def __init__(self, out, prop, formula):
            formula = formula.copy()
            formula._parsed = None
            super().__init__(out, prop, formula)

    class RepeatsKept(Certificate):
        """Names a clause that repeats a literal as if it did not."""
        judges = ("strict",)

        def __init__(self, out, prop, formula):
            formula = formula.copy()
            formula._parsed = formula._places()[0], (), tuple(formula.clauses)
            super().__init__(out, prop, formula)

    class HintsReversed(Certificate):
        def hints(self, lits, mark):
            return super().hints(lits, mark)[::-1]

    class FirstHintMissing(Certificate):
        def hints(self, lits, mark):
            return super().hints(lits, mark)[1:]

    class LastHintMissing(Certificate):
        def hints(self, lits, mark):
            return super().hints(lits, mark)[:-1]

    class RootTakenForGranted(Certificate):
        def hints(self, lits, mark):
            facts = set(self._unit.values())
            return [h for h in super().hints(lits, mark) if h not in facts]

    class CandidateMissing(Certificate):
        def lemma(self, lits, hints, candidates=()):
            super().lemma(lits, hints, list(candidates)[1:])

    class CandidateUnexplained(Certificate):
        def lemma(self, lits, hints, candidates=()):
            super().lemma(lits, hints, [(h, ()) for h, _ in candidates])

    class PivotLost(Certificate):
        def _add(self, lits, hints):
            return super()._add(sorted(lits), hints)

    class DeletionsMissing(Certificate):
        def deleted(self, h):
            pass

    class DeletesAnother(Certificate):
        def deleted(self, h):
            super().deleted(max(h - 1, 0))

    class NeverEnds(Certificate):
        def seal(self):
            pass

    class EndsTooSoon(Certificate):
        def lemma(self, lits, hints, candidates=()):
            super().lemma(lits, hints, candidates)
            self._add((), hints)

    return [c for c in locals().values() if isinstance(c, type)]


def self_test(seed, instances, lean):
    cnt, found, zero = run(seed, instances, lean)
    failed = bool(found or zero)
    print(f"the real certificate: {sum(map(len, found.values()))} mismatches, "
          f"categories at zero {zero} -> {'FAIL' if failed else 'clean'}")
    for stub in stubs():
        _, found, _ = run(seed, instances, lean, stub)
        by = {judge: sum(len(v) for k, v in found.items() if k.startswith(judge))
              for judge in ("strict", "lean")}
        missed = [j for j in getattr(stub, "judges", by) if not by[j]]
        failed |= bool(missed)
        print(f"{stub.__name__:22} strict {by['strict']:4}  lean {by['lean']:4} -> "
              f"{'NOT FLAGGED BY ' + ', '.join(missed) if missed else 'flagged'}")
    _, _, zero = run(seed, 0, lean)
    print(f"zero instances: {len(zero)} categories at zero")
    failed |= len(zero) != len(REQUIRED)
    print("self-test " + ("FAILED" if failed else "passed"))
    return 1 if failed else 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--seed", type=int, default=DEFAULT_SEED)
    ap.add_argument("--instances", type=int, default=DEFAULT_INSTANCES)
    ap.add_argument("--lean", default="lean", metavar="COMMAND",
                    help="how to run Lean 4.35 or later (default: %(default)s)")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--no-write", action="store_true",
                    help=f"do not write {RESULTS.name}")
    args = ap.parse_args(argv)
    if NATIVE:
        register_native(cdclkit_native)
    else:
        print("no native checker that writes LRAT: only the Python one is judged",
              file=sys.stderr)
    if args.self_test:
        return self_test(args.seed, min(args.instances, SELF_TEST_INSTANCES), args.lean)

    start = time.monotonic()
    cnt, found, zero = run(args.seed, args.instances, args.lean)
    elapsed = time.monotonic() - start
    print(f"seed {args.seed}, {args.instances} instances, {elapsed:.1f}s")
    for key in sorted(cnt):
        print(f"  {cnt[key]:9d}  {key}")
    for category in zero:
        print(f"COVERAGE FAILURE: category {category} stayed at zero")
    for label, cases in sorted(found.items()):
        i, cnf, lrat = min(cases, key=lambda c: len(c[1]) + len(c[2]))
        print(f"MISMATCH {label}, {len(cases)} times; the smallest is instance {i}:")
        print(f"  {cnf!r}\n  {lrat!r}")
    if not args.no_write:
        version = subprocess.run([*shlex.split(args.lean), "--short-version"],
                                 capture_output=True, text=True).stdout.strip()
        RESULTS.write_text(json.dumps({
            "corner": "lrat",
            "seeds": [args.seed],
            "instances": args.instances,
            "steps": cnt["steps"],
            "per_category_counts": dict(sorted(cnt.items())),
            "mismatches": {k: len(v) for k, v in sorted(found.items())},
            "lean": version,
            "runtime_seconds": round(elapsed, 1),
            "not_checked": NOT_CHECKED,
        }, indent=2) + "\n")
    if found or zero:
        return 1
    print("both judges agreed with every verdict and every category was reached")
    return 0


if __name__ == "__main__":
    sys.exit(main())
