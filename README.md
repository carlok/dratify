# dratify

**Check a DRAT/DRUP proof of unsatisfiability, inside your Python process.**

A SAT solver that answers "unsatisfiable" is asking to be trusted. A DRAT proof
is how it stops asking: the solver logs every clause it derives, and a checker
that shares no code with it replays the log and confirms the empty clause
really follows.

Emitting those proofs is routine. PySAT exposes them from six solver families
with `with_proof=True` / `get_proof()`. *Checking* them from Python has not
been practical: `drat-trim` is C you compile and shell out to, and the only
checker on PyPI installs on Linux x86-64 under Python ≤ 3.10 alone.

```bash
pip install dratify              # pure Python, zero dependencies
```

```python
from pathlib import Path
from dratify import parse_dimacs_file, check_proof

formula = parse_dimacs_file("problem.cnf")
result = check_proof(formula, Path("proof.drat").read_text())

print(result.ok)              # True  -- the refutation is genuine
print(result.reached_empty)   # True  -- the empty clause was derived
```

No subprocess, no compiler, no temporary files.

**Use this if:**

- ✅ You have a DRAT or DRUP proof and need to verify it
- ✅ You are about to act on "no solution exists"
- ✅ You want it in-process, from Python or Rust, on any platform
- ✅ You want two independent implementations that agree

**Use something else if:**

- ❌ You want to *solve* rather than check → [PySAT](https://pypi.org/project/python-sat/), or [cdclkit](https://pypi.org/project/cdclkit/)
- ❌ You only ever look at SAT answers — then you do not need this at all

The same checker is published as a Rust crate, for use from Rust directly:

```bash
cargo add dratify                # https://crates.io/crates/dratify
```

**Want the Rust checker from Python?** This package deliberately ships no
compiled extension of its own -- installing a proof checker should never need a
toolchain. Instead it exposes a seam, `register_native()`, and anything that
already embeds the crate can supply an implementation. Today that is
[`cdclkit-native`](https://pypi.org/project/cdclkit-native/):

```bash
pip install "cdclkit[native]"    # brings wheels that register with dratify
```

After that, `engine="auto"` uses the Rust checker (~15x faster; see Speed)
with no further configuration.

## Why you would want this

Something reported that no solution exists, and you are about to act on it.
Ship the hardware. Declare the configuration impossible. Sign off the safety
argument. Close the bug as "cannot happen".

That report is a bare assertion from a large, aggressively optimised program.
A "yes" answer from a solver checks itself — walk the clauses, confirm each has
a true literal. A "no" answer does not: it is a claim about all 2^n
assignments, and nothing about it is verifiable unless the solver shows its
work.

DRAT is how it shows its work, and this is what reads it. Emitting proofs is
routine; PySAT exposes them from six solver families. Checking them from Python
has not been practical until now, and checking them from Rust meant shelling
out to a C program.

**When not to.** If you want to *solve* rather than check, this is not that —
use [PySAT](https://pypi.org/project/python-sat/) or, from Rust, an established
solver crate. If you never look at UNSAT answers, you do not need this at all.

## Check a proof from PySAT

```python
from pysat.solvers import Glucose42
from dratify import parse_dimacs_file, check_proof, to_dimacs

formula = parse_dimacs_file("problem.cnf")
clauses = [[to_dimacs(lit) for lit in c] for c in formula.clauses]

with Glucose42(bootstrap_with=clauses, with_proof=True) as s:
    assert not s.solve()
    proof = s.get_proof()

result = check_proof(formula, "\n".join(proof))
print(result.ok)          # True -- the refutation is genuine
```

No subprocess, no compiler, no temporary files.

The file is parsed here rather than by PySAT on purpose. SATLIB's benchmark
files end with a `%` line, and `pysat.formula.CNF(from_file=...)` stops on it
with `ValueError: invalid integer token`; this parser reads them.

**Before python-sat 1.9.dev16, PySAT's CaDiCaL proofs arrived truncated.**
Every CaDiCaL that PySAT ships (`Cadical103`, `Cadical153`, `Cadical195`,
`Cadical300`) wrote its proof through a C `FILE*` that `get_proof()` read before
it had been flushed, so the end of the proof, usually including the empty
clause, was still in a buffer. On 50 SATLIB `uuf100` instances on macOS,
1.9.dev15 gave 4 to 8 of 50 that verify as shipped, and all 50 after a flush.
`drat-trim` agrees. CaDiCaL itself was not at fault: the same version built
standalone writes proofs that verify. Glucose and Lingeling write text proofs,
which line buffering flushes; on Windows that buffering is compiled out and
every solver was affected
([pysathq/pysat#233](https://github.com/pysathq/pysat/issues/233)).
**1.9.dev16 fixes it:** the same 50 instances verify 50 of 50 on all four
CaDiCaL versions, with no flush. On an older python-sat, flush first:

```python
import ctypes
from pysat.solvers import Cadical195
from dratify import parse_dimacs_file, check_proof, to_dimacs

formula = parse_dimacs_file("problem.cnf")
clauses = [[to_dimacs(lit) for lit in c] for c in formula.clauses]

with Cadical195(bootstrap_with=clauses, with_proof=True) as s:
    assert not s.solve()
    ctypes.CDLL(None).fflush(None)   # only needed before python-sat 1.9.dev16
    proof = s.get_proof()

result = check_proof(formula, "\n".join(proof))
print(result.ok)          # True -- before 1.9.dev16, often False without the flush
```

On Windows the flush is `ctypes.cdll.ucrtbase._flushall()`.

## Hand the result to a verified checker

This checker is tested against others. It is not proved correct, and some are.
What they read is LRAT, a proof with the reason for every step written down, so
that checking it takes no search. With `lrat=`, the check writes one:

```python
from pathlib import Path
from dratify import parse_dimacs_file, check_proof

formula = parse_dimacs_file("problem.cnf")
result = check_proof(formula, Path("proof.drat").read_text(), lrat="proof.lrat")

print(result.ok)              # True  -- and proof.lrat says why, step by step
```

Two checkers that read it are `LRAT.check` in the standard library of Lean 4.35
and later, and [`cake_lpr`](https://github.com/tanyongkiam/cake_lpr), which takes
`problem.cnf proof.lrat`. Each comes with a proof that what it accepts is
unsatisfiable, and refuses a certificate that is wrong, so by then nothing in this
package has to be trusted. `LRAT.check` takes a formula and not a file, so something
has to read `problem.cnf` for it. `campaign/lrat_referee.lean` is a short program
that does.

- The certificate is text. `cake_lsr`, the faster checker in the same repository as
  `cake_lpr`, reads only binary LRAT.
- Clauses go by their number in the file, so give the other checker the same file.
  A formula built in Python, or changed after it was read, goes by what
  `write_dimacs` writes.
- By its source, `cake_lpr` wants one clause on each line and a header that is right.
  For a file that is not like that, write a new one with `write_dimacs`, and read that
  one for the check.
- Both engines write the same certificate, byte for byte. A `cdclkit-native` built
  on an older version of the crate cannot, and `engine="auto"` is Python then.
- Expect it to take about a third longer than a plain check. For 32 proofs from
  CaDiCaL and kissat the certificate was 1.5 to 4.3 times the size of the proof. A
  short proof can have a much longer one, as every literal that propagation finds in
  the formula gets a line.
- When `ok` is false the certificate stops short of the empty clause, and proves
  nothing.

Lean's is the one tried here: `campaign/gen_lrat.py` had it judge 6,000
certificates.

## Two engines, and that is the point

Proof checking is the one domain where two independent implementations agreeing
*is* the evidence. This ships both:

| | |
|---|---|
| **Pure Python** | zero dependencies, runs anywhere Python does |
| **Rust** ([crate](https://crates.io/crates/dratify)) | ~15x faster; reachable from Python via `register_native()` |

Neither is the "real" one. They have been differentially tested against each
other on acceptances *and* on rejections, and they agree.

<!-- readme-test: skip -- a signature listing, not a program -->
```python
check_proof(formula, proof, engine="python")   # always available
check_proof(formula, proof, engine="native")   # once an implementation is registered
check_proof(formula, proof, engine="auto")     # default: native when present
```

## What it checks

- **RUP** (reverse unit propagation) — the common case.
- **RAT** (resolution asymmetric tautology) — the "A" in DRAT, checked properly:
  pivot on the first literal, resolvent against every clause containing its
  negation, RUP on each.
- **Deletion**, applied by default, except for a clause that is unit under the
  root assignment: one literal true and the rest false. That deletion is ignored
  and counted in `ignored_deletions`, because every clause that propagated a root
  literal has that shape and the root assignment is not undone. Ignoring a
  deletion is sound for an UNSAT certificate. RAT is not monotone, so RAT steps
  are checked against the clauses present, ignored deletions included.

Checking is **forward**: every step is verified, rather than working backwards
from the empty clause as `drat-trim` does. That makes it slower on large proofs
and means a corrupted step is caught where it occurs. A refutation is final: once
the clauses conflict at the root, later deletions cannot undo it and later
additions pass, and a formula propagation refutes on its own is accepted with its
proof unread. Both are sound, since a satisfiable formula cannot get there.

## Speed

Every number here is regenerated by `python bench/repro.py`, which builds the
instances, obtains proofs from whichever solvers are on `PATH`, times both
engines, and cross-checks `drat-trim` when it is installed. It writes the whole
result set, with the host and versions attached, to `bench/results.json`.

Measured on Darwin arm64, Python 3.14, proofs from CaDiCaL and kissat:

| proof | steps | pure Python | Rust | Rust vs Python | drat-trim |
|---|---|---|---|---|---|
| uuf100-01 (cadical) | 671 | 0.010s | 0.001s | 11.4x | 0.032s |
| php(8,7) (cadical) | 13,001 | 0.258s | 0.020s | 12.8x | 0.048s |
| php(9,8) (cadical) | 109,179 | 7.00s | 0.44s | 15.9x | 0.38s |
| uuf250-01 (kissat) | 251,243 | 63.1s | 2.92s | 21.6x | 1.37s |
| php(10,9) (cadical) | 856,267 | 148.0s | 8.24s | 18.0x | 4.30s |

Across all 12 measurements the Rust engine's geometric mean is **about 15x**
over pure Python, and the ratio grows with proof size.

**Read the per-instance numbers as a range, not as values.** Two runs of the
script on this machine gave geometric means of 14.7x and 14.9x — stable — while
individual ratios moved between 11x and 22x, one of them by a third. The
absolute times are worse: `uuf250-01` took 43.9s of pure Python in one run and
63.1s in another, because the second shared the laptop with a compile. Run
`repro.py` on an otherwise idle machine, and treat the geometric mean as the
figure and any single row as an illustration.

Against `drat-trim` the pattern is the one forward checking implies: Rust wins
by 20-50x on small proofs, where `drat-trim` pays process startup and cannot be
called in-process at all, and loses about 2x on the largest, where the backward
pass gets to skip work.

### What "skip work" means

`drat-trim` verifies only the lemmas its refutation needs. On `uuf100-01` it
reports *"304 of 403 lemmas in core"* — the other 99 are never examined. So
corrupting one of them is a proof `drat-trim` still calls VERIFIED, and this
checker rejects at the step where the corruption is.

`bench/repro.py` demonstrates exactly that: of 36 perturbed proofs, the two
tools agree on 33, and the 3 they split on are all this direction. **Zero** are
the direction that would matter — this checker accepting something `drat-trim`
rejects — and the script fails the run if one ever appears.

That is the trade the speed table is buying, in both directions.

## Tests

323 tests and 93% statement coverage, of which the enforced floor is 80% — the
percentage is a snapshot, the floor is the gate. Fifty-seven of the tests need a
native checker and two need `python-sat`, and both kinds skip without them, so
the dependency-free job runs 264 and two separate jobs (below) run the rest,
failing if anything they exist for was skipped. The negative cases carry
most of the weight: a checker that accepts everything passes any suite that
only feeds it valid proofs, so there are tests for truncated proofs, bogus
refutations of satisfiable formulas, clauses that are neither RUP nor RAT, and
the tautological-resolvent case that makes some surprising clauses vacuously
RAT.

```bash
make test        # or: PYTHONPATH=src python3 -m unittest discover -s tests
make coverage    # floor is 80%
make fuzz        # randomised; SEED=n reproduces a run
```

The package lives under `src/`, so it has to be on the path to be imported
without installing — `make` handles that.

The coverage tool uses the standard library's `trace` module, so checking this
package needs no more dependencies than using it.

A separate CI job builds the native checker from the commit under test and
runs the whole suite with it (`make test-native` locally). That covers
`tests/test_differential.py`, which compares the two implementations on every
result field over a 150-instance random sweep plus hand-written cases, and the
native twin of every engine-specific test. That job fails if any test that
needs the native checker *skips* — the agreement claim above is only worth
making while something is checking it.

Agreement between two implementations of one design is weaker evidence than it
sounds: both can share a mistake, and in 0.1.6 both did (a lemma that was unit
at the root when added did not extend the root assignment, so valid proofs were
rejected). So both are also compared against `tests/naive.py`, a deliberately
slow RUP checker that shares no code or data structures with either, on random
proofs aimed at that case. That comparison found nothing until its generator
was aimed; it runs in the suite and in the weekly fuzzer.

## Honest limitations

- Forward checking only. Backward checking would close the large-proof gap.
- A proof may name a variable up to 2^20 past the formula's count, or further if
  it has that many literal occurrences. Past that `check_proof` raises `ValueError`,
  so one line cannot ask for 10^11 variables. Valid proofs numbering fresh variables
  above that are refused.
- Lines end at `\n`, with one optional `\r` before it. CR-only files raise
  `ValueError`, and so does a `\r` between tokens; a form feed or any other
  character in a comment stays in the comment. `parse_dimacs_file` reads the bytes
  as they are. `Path.read_text()` does not: its universal newlines turn a stray `\r`
  into a line break before any parser sees it, so a comment can end early.
- Tokens are separated by ASCII whitespace and integers are `-?[0-9]+`, in formulas
  and in proofs. `1_0`, `+1`, Unicode digits and a no-break space raise.
- Deletion follows `drat-trim`'s operational reading for reason clauses (Rebola-Pardo
  and Biere, 2018), not the specified one, approximated by the root-unit test: a
  clause that only looks like a reason is kept as well. A proof that relies on a
  real reason being gone can be rejected. Keeping a look-alike changes the deletion
  counters and, as far as the campaign could find, no verdict: its literals are all
  decided at the root, so it never propagates, and the reason it duplicates forces
  the same RAT check.
- No binary DRAT format yet; text proofs only.
- Not formally verified. It is carefully written, differentially tested against
  a second implementation, and cross-validated against `drat-trim` — which is
  not the same thing as a machine-checked proof of the checker itself. If you
  need that, write an LRAT certificate and give it to a checker that has one: see
  [above](#hand-the-result-to-a-verified-checker).

## Related

[`cdclkit`](https://pypi.org/project/cdclkit/)
([source](https://github.com/carlok/cdclkit)) is a from-scratch CDCL SAT
solver by the same author that uses this package to check its own refutations.
You do not need it to use `dratify` — checking a proof should never require
installing a solver, which is why these are separate packages.

## Generating code against this?

[AGENTS.md](AGENTS.md) lists the API's sharp edges — the mistakes that have
actually been made, not hypothetical ones. Worth reading before writing a line.
Agents that edit this repository should follow the commit and coverage rules
there too.

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md). Report security vulnerabilities privately
as described in [SECURITY.md](SECURITY.md), not via a public issue. This project
follows the [Contributor Covenant](CODE_OF_CONDUCT.md).

## Licence

Apache-2.0. See [LICENSE](LICENSE).
