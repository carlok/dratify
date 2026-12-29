# Changelog

All notable changes to this project are documented here.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

Versions are published to [PyPI](https://pypi.org/project/dratify/) as
`dratify` and to [crates.io](https://crates.io/crates/dratify) as the `dratify`
crate. The two are released together and are meant to be a matching pair; from
0.1.4 a test enforces that their version strings agree.

## [Unreleased]

## [0.2.0] — 2026-12-29

`check_proof` can now write an LRAT certificate, so that an UNSAT answer need not rest
on this package: a checker that is itself verified can check the certificate in turn.
Everything else works as in 0.1.11. In Rust, ask for `dratify = "0.2"`: Cargo does not
go from 0.1 to 0.2 on its own.

### Added

- **LRAT output.** `check_proof(formula, proof, lrat="proof.lrat")` writes a
  certificate while it checks: every step with the clauses that prove it, for a
  checker that is itself verified, such as the one in Lean's standard library or
  `cake_lpr`. RAT steps and deletions are covered, and clauses keep their numbers from
  the DIMACS file, tautologies included. `lrat` takes a path or a text stream, and
  `DRATChecker` a stream. Lean's checker accepted all 2,364 refutations of the new
  `campaign/gen_lrat.py`; `cake_lpr` has not been tried. No verdict changes. A check
  without `lrat` takes about 2% more instructions, because reasons are now recorded.
- The crate writes the same certificate, byte for byte: `Checker::with_lrat` and
  `Checker::take_lrat`. From Python that takes a native module with a
  `check_proof_lrat` function. With one that has none, `engine="auto"` is the Python
  checker when `lrat` is given, and `engine="native"` raises.

### CI

- The `differential` job runs the whole suite with the Rust checker, not two
  modules, and fails if any native test skips. The native halves of the 0.1.11
  fix tests had skipped on every CI run since they were added.
- A new `msrv` job checks the crate on its declared `rust-version`.
- `tests/build_native.sh` gives cdclkit's engine this crate as a path. It used a
  `[patch]`, which Cargo ignores once the minor version changes.
- A release runs `cargo test` before either registry publishes, and ends by
  creating the GitHub Release from the version's section of this file.

### Tests

- `d 0`, on both engines: an ignored deletion, after which the next line is
  read as written.

### Fixed

- `make test-native` failed even with the native checker installed: it asserted
  `native_available()`, which is False until a checker is registered. It now
  runs `tests/run_native_suite.sh`, the same script as CI.

## [0.1.11] — 2026-11-09

### Fixed

- **A refutation of a satisfiable formula was accepted, on both engines.**
  `(1) (-1 2)` with the proof `d -1 2 0`, `-2 0`, `0` returned `ok=True`. The
  deletion erased the clause that was the reason for 2 and left 2 true at the
  root, because only clauses of at most one literal were spared. So `(-2)` passed
  as vacuously RAT, was found false at the root and set the root conflict, and the
  empty clause passed on that. A deletion is now ignored when the clause, as a
  set, is unit under the root assignment: exactly one literal true and all the
  others false. Every reason clause has that shape, so every root literal stays
  supported by a live clause. Such a deletion counts in `ignored_deletions` and the
  clause stays in place for RUP and RAT alike. Once the root has conflicted, every
  deletion is ignored, because the assignment there depends on watch order. With
  `apply_deletions=False`, nothing changes. Found by the soundness campaign.

- **A comment ended at a form feed, so a satisfiable file could be refuted.**
  `str.splitlines` ends a line at nine characters besides the newline, and both
  parsers used it, so the rest of a comment was read as text. `p cnf 1 1`, `c<FF>p
  cnf 1 2`, `1 0`, `c<FF>-1 0` parsed to `(1) (-1)` and got past `strict=True`, on a
  file minisat, cadical and kissat call satisfiable. A line now ends at `\n`, with
  one optional `\r` before it, in `parse_dimacs`, `parse_proof` and
  `parse_dimacs_file`, which no longer lets universal newlines rewrite a stray
  `\r`. Found by the soundness campaign.

- **`DRATChecker` used directly still had the hole 0.1.7 closed.** Validation lived
  in `check_proof` only, so `DRATChecker(f).check([("a", (-1,)), ("a", ())])` got
  `ok=True` on the satisfiable formula `(1)`, and `check_step` read an unknown kind
  as an addition. `check`, `check_step` and the constructor now validate what they
  are given, and `check_proof` validates `CNF.clauses` before either engine runs,
  so a negative literal written there raises `ValueError` on both, where Python
  called the formula refuted and native raised `OverflowError`. Found by the
  soundness campaign.
- A clause repeating a literal on `CNF.clauses` is the same clause without the
  repeat, on both engines and in the Rust `Checker::new`. It used to fail closed.
- `CNF(1 << 32)` gets one answer: the native engine is now given the variables the
  clauses use, as the Python checker sizes itself, rather than `nvars`. That also
  makes the Rust docs' claim about `dratify`'s sizing true. Literals that `Lit`
  cannot hold raise `ValueError` rather than `OverflowError`.

- `failed_clause` differed between the engines when a rejected step repeated a
  literal: `1 1 0` gave `(0,)` from Python and `(0, 0)` from native. Both now report
  the step as the proof wrote it, as does `failed_clause` on the Rust `CheckResult`,
  which had the repeat removed. Found by the soundness campaign.

- **A valid proof could raise over the number of a fresh variable, and a comment
  could change that.** The guard against hostile literals bounded a proof's
  variables by the formula's count plus the larger of its literal occurrences and
  its text's length, so `7 0` on a small formula raised, the same line after a
  comment did not, and a list of steps got a tighter bound than the same proof as
  text. The bound is now the formula's count plus the larger of its occurrences and
  2^20, the amount `parse_dimacs` already accepts from any file. It reads only the
  steps, and `DRATChecker` applies it too. Every proof the occurrence bound accepted
  stays accepted. A proof that only the text's length let through, naming a variable
  more than 2^20 past the formula with fewer occurrences than that, now raises.
  Found by the soundness campaign.

- `check` on a checker already in use reported things that had not happened: the
  square with the lemma `(1)` and no empty clause got `ok=True`, `reached_empty=True`
  and "input formula is refuted by unit propagation alone", because `check` read a
  conflict from a verified lemma as the input's. Calling `check` after a rejected
  step overwrote its reason with "every step verified". Only the input being refuted
  now skips the proof, a second piece of a proof is read, and a proof that is over is
  not read further, on both checkers. Found by the soundness campaign.

- A step whose literals were a set, or not a collection at all, raised `TypeError` on
  Python and got a verdict from native, in whatever order the set iterated. A set has
  no first literal and the first literal is the RAT pivot, so all of these raise
  `ValueError` on both, as a malformed step already did. Found by the soundness
  campaign.

### Changed

- Tokens are what a DIMACS reader takes them to be, in both parsers: separated by
  ASCII whitespace, and integers are `-?[0-9]+`. `int()` and `str.split()` also
  accepted `1_0`, `+1`, digits from any script and a no-break space between tokens,
  and a no-break space before `c` turned a clause line into a comment, losing the
  clause. All of those raise, with the line.
- A header is exactly `p cnf <vars> <clauses>`. Tokens after the fourth raise; they
  used to be dropped, along with any clause written there. `pq cnf 1 1` is not a
  header and raises too.
- A second `p cnf` line raises `ValueError`, in strict and lenient mode alike. It
  used to replace the first, which is what let a hidden clause past `strict=True`.
- CR-only line endings raise `ValueError`, as does a `\r` between tokens. They were
  read as line breaks, which nothing else that reads these files agrees on.
- `CheckResult.report()` no longer calls every ignored deletion a unit deletion.

### Documentation

- A refutation is final, and now says so. Once the clauses conflict at the root,
  later deletions cannot undo it and every later addition passes, whatever is left.
  The docs promised checking against the clauses present without that exception,
  and `SECURITY.md` and `AGENTS.md` did not mention a formula refuted by propagation
  alone, which is accepted with `reached_empty=True` and its proof unread. No
  behaviour changed: all of this is sound, and it is pinned by
  `tests/test_refutation_is_final.py`.

### Tests

- CI has a `lint` job that byte-compiles `src`, `tests` and `bench` on Python
  3.10, the oldest supported version. The tests only reach what they import, so
  a syntax error in a script nothing imports used to get through. `make lint`
  runs the same check before `cargo test` and clippy.

## [0.1.10] — 2026-10-24

### Fixed

- **A proof step written after a `0` on the same line was never checked.**
  `parse_proof` read a proof one line at a time, stopped at the line's first
  `0`, and ignored the rest. So in `1 2 0 3 0` an invalid `(3)` was skipped,
  and a proof containing it could be reported as "every step verified". The
  verdict itself was never wrong, since the steps that were read refute the
  formula on their own, but a forward checker promises to check every step
  the solver wrote. The same bug lost the empty clause in `1 0 0`, rejecting
  a valid proof. Both engines were affected: text is parsed once, in Python,
  for either.
- A text proof is now read as a stream of 0-terminated clauses, the way
  drat-trim reads it: a line break is whitespace, several clauses may share a
  line, and one clause may span lines. A `d` starts a deletion only at the
  start of a clause.

### Changed

- Anything that is not part of a clause is now an error, where it used to be
  ignored: text after a `0` (`1 0 junk`, `1 0 c note`), a `d` inside a clause,
  a `d` with no clause after it, and a clause still open at the end of the
  proof. Every message names the line. Comment lines, whose first character
  is `c`, are still skipped.

### Tests

- `tests/test_proof_stream.py`, with the checking cases on both engines.
- A fifth fuzz property: re-flowing a proof's whitespace must not change what
  it parses to.

## [0.1.9] — 2026-10-24

### Fixed

- **A proof step that repeats a literal was misread, in both checkers.** A
  clause is a set, so `1 1 0` is the clause (1), but both checkers counted
  occurrences. A lemma whose only non-false literal was written twice looked
  like it had two free literals and never became unit at the root, so a later
  step that needed it was rejected: `1 0` then `0` verified, while `1 1 0`
  then `0` did not. `d 1 1 0` also got past the rule that unit deletions are
  ignored, and deleted the unit. Repeats are now removed when a step is read,
  keeping the first occurrence, so the RAT pivot is unchanged. This was a
  false rejection, never a false acceptance: no invalid proof was accepted.
  Formulas were not affected, because `CNF.add` already drops repeats.

### Tests

- `tests/naive.py`, the independent reference, made the same mistake, and so
  could not catch this one. It now treats clauses as sets. Its property test
  and the two-checker agreement fuzz now generate repeated literals.
- `tests/test_repeated_literals.py`, on both engines, and Rust unit tests for
  the same cases.

## [0.1.8] — 2026-10-23

A documentation release: no change to parsing or checking.

### Documentation

- README: python-sat 1.9.dev16 fixes the truncated CaDiCaL proofs
  ([pysathq/pysat#233](https://github.com/pysathq/pysat/issues/233)). Checked
  on the same 50 `uuf100` instances: 50 of 50 verify on all four CaDiCaL
  versions with no flush, against 4-8 of 50 on 1.9.dev15. The `fflush`
  workaround stays, marked as needed only for older versions.
- Rust API: `Checker` documents that its memory grows with the largest
  literal it is given, and that callers handling untrusted input should bound
  it.
- Python 3.15 classifier.

### CI

- `ci.yml` can be re-run by hand (`workflow_dispatch`), for runner image
  changes such as `ubuntu-latest` moving to Ubuntu 26.

## [0.1.7] — 2026-10-04

Three checker bugs, found while tracing why PySAT's CaDiCaL proofs fail to
verify. One of them is a soundness hole; upgrade.

### Security

- **The pure-Python checker accepted refutations of satisfiable formulas when
  a list of steps contained a negative literal.** Internal literals are
  non-negative; Python indexed the value array with a negative one, counting
  from the end, and `[("a", (-5,)), ("a", ())]` against the satisfiable
  `1 2 / -2 3` returned `ok=True`. Reachable through `check_proof` with a list
  of steps or a `MemoryProof` -- the mistake it takes is passing DIMACS
  integers where internal literals belong, which `AGENTS.md` calls the most
  common one. **Text proofs were not affected** (the parser converts), and
  neither were proofs from cdclkit's solver, which writes internal literals.
  The Rust checker refused with an unexplained `OverflowError`. Every step is
  now validated before either checker runs, and a negative or non-integer
  literal raises `ValueError` naming `from_dimacs`.
- **A huge literal in a list of steps had no bound.** The round-1 guard covered
  text proofs only, so one literal could make either checker size its arrays
  for 10^11 variables. The bound now applies to every input shape.

### Fixed

- **Valid proofs were rejected when a lemma was unit at the root on arrival.**
  A new lemma of two or more literals was attached watching its first two,
  whatever their values. If the root assignment had already falsified all but
  one, its last literal should have become true at the root and propagated;
  nothing made it so, and a later lemma that needed it was rejected as neither
  RUP nor RAT. Both implementations shared the design, so comparing them could
  not find it. Found in a CaDiCaL 1.0.3 proof of SATLIB `uuf100-0142` that
  drat-trim verifies in both directions; reduced to seven clauses in
  `tests/test_root_units.py`. Rejecting a valid proof is the safe direction,
  but it is still wrong.
- **Valid short proofs of larger formulas were refused as malformed.** The
  round-1 guard against hostile proof literals bounded them by the *proof's*
  length, so `6 0` for a seven-variable formula raised `ValueError`. The bound
  now counts the formula's variables, and lives in `check_proof`, where the
  formula is known; `parse_proof` itself no longer bounds anything, since
  parsing allocates nothing per variable.
- **A DIMACS header could not declare more variables than its file had
  characters**, which refused real instances that declare variables they do
  not use. Up to 2^20 declared variables are now accepted from any file, and
  the checker sizes its arrays by the variables the clauses use rather than
  by the header.
- `resolvents_checked` differed between the two checkers after a deletion --
  same verdict, different count -- because Rust removed clauses from its
  occurrence lists with `swap_remove`, changing the order RAT tries
  resolvents in. Found by the fuzzer at round 6,631 of seed 1.

### Changed

- **The README's PySAT section states the established cause** of the CaDiCaL
  proofs that do not verify. It is PySAT's binding, not CaDiCaL: every CaDiCaL
  PySAT ships (`Cadical103`, `153`, `195`, `300`) writes binary DRAT into a
  stream `get_proof()` reads before it is flushed. 4-8 of 50 `uuf100` proofs
  verify as shipped, all 50 after `fflush`, for every one of the four. (A
  first count said 49 for `Cadical103`; that last proof was the root-unit bug
  above, in this checker.) The README gives the one-line
  workaround as a runnable example, and CI runs it on Linux. 0.1.6 had said the
  cause was not established and named only `Cadical153`.

### Added

- `tests/naive.py`, a reference RUP checker sharing no code with either
  implementation, and a property test and fuzz property comparing both
  checkers against it on proofs aimed at root-unit lemmas. The first version
  of that test passed against the broken checker; the generator now targets
  the case.
- CI and the weekly fuzzer build the native checker from this commit's
  `rust/` (`tests/build_native.sh`) instead of installing the published
  cdclkit-native, which embeds the last *released* crate. Changes to the crate
  were otherwise never compared with the Python checker before they shipped.
- `tests/test_differential.py` compares every result field, on rejections as
  well as acceptances.

## [0.1.6] — 2026-10-04

The checker is unchanged. The PySAT example on the package page was broken for
SATLIB files, and the release pipeline would publish from a branch.

### Fixed

- **The README's PySAT example failed on SATLIB files, on its first line.**
  It loaded the formula with `pysat.formula.CNF(from_file=...)`, which stops at
  the `%` line SATLIB benchmark files end with: `ValueError: invalid integer
  token`. The checker never ran. Nothing executed the example, so it read that
  way through five releases. It now parses with this package, which reads
  those files, and hands PySAT the clauses. Run verbatim on `uuf100-01` and
  `uuf250-01` as distributed, both print `True`.
- The README now says which PySAT solvers produce checkable proofs. On 50
  SATLIB `uuf100` instances with python-sat 1.9.dev15, Glucose 4.2, Glucose 4
  and Lingeling verified 50 of 50; **CaDiCaL 1.5.3 verified 7 of 50**, the rest
  never deriving the empty clause. `drat-trim` agreed on all 12 instances
  cross-checked.
- The README examples read their files with `Path.read_text()` instead of
  `open(...).read()`, which left the handle open and warned under `-W error`.

### Added

- `tests/test_readme.py` runs every Python example in the README and checks it
  prints what its comments promise. A CI job installs `python-sat` and fails if
  the PySAT example's test skipped.
- CI runs Python 3.15 (currently a release candidate).

### Security

- **A branch could publish a release.** `release.yml` also accepted
  `workflow_dispatch`, which runs the workflow from whichever branch is
  selected and skipped the tag-must-match-version check. The `pypi` and
  `crates` environments had no ref policy. Both are now restricted to `v*` tags
  in the repository settings, the dispatch trigger is gone, and the build job
  fails outright for any ref that is not a tag.

## [0.1.5] — 2026-09-03

Documentation only; no behaviour change. 0.1.4 published a speed range that a
second run of its own benchmark script contradicted.

### Fixed

- **The Rust-vs-Python figure was a single-sample range.** 0.1.4 said "12x to
  18x". A second run of `bench/repro.py` on the same machine gave 11.4x to
  21.6x. The geometric mean was stable across both (14.7x and 14.9x); the
  individual ratios were not, and `uuf250-01` took 43.9s of pure Python in one
  run against 63.1s in the other, the second having shared the machine with a
  compile.

  The README now leads with the geometric mean — **about 15x** — states the
  observed spread as a spread, and says why a single row is an illustration
  rather than a measurement. `bench/repro.py` repeats the warning where someone
  about to run it will see it: run it alone, under `caffeinate -i` on macOS,
  and quote the mean.

  This is the rule the sibling project's release runbook already stated, and
  the script that exists to stop unreproducible numbers being published was the
  thing that published one.

## [0.1.4] — 2026-09-03

Nothing in the checker's behaviour changed. What changed is that the claims
made for it are now reproducible, and several were wrong.

### Added

- **`bench/repro.py`** regenerates every performance figure this project
  publishes: it builds the instances, obtains proofs from whichever solvers are
  on `PATH`, times both engines, cross-checks `drat-trim` when installed, and
  records the host, CPU and versions alongside the numbers.
- **`tests/fuzz.py`** and a weekly workflow at four seeds. It asserts that the
  parsers fail as `ValueError` rather than crash or hang on random text, and
  that the two checkers agree on every `CheckResult` field on inputs neither
  author chose. The job fails if no native checker was installed, since half
  the properties would otherwise pass without being tested.
- **`tests/test_packaging.py`**: the Python package, the crate and
  `__version__` must agree. They had agreed only because someone kept them in
  step by hand; `release.yml` compares the tag against the sdist filename and
  would not have noticed the crate drifting.
- `CHANGELOG.md`, `CONTRIBUTING.md`, `docs/RELEASING.md`, and a `Makefile`. The
  working test invocation existed only inside CI, so a fresh clone running the
  obvious command got six import errors.

### Fixed

- **The published speed numbers were not reproducible and were wrong.** The
  README's table came from CNF files absent from the repository; "~18x" was the
  top of a range quoted as typical. Measured: **12x to 18x**, geometric mean
  14.7x over 12 measurements, growing with proof size.
- **"On 10 proofs from two solvers, dratify and drat-trim agreed on every
  case"** had nothing behind it — no script, no CI job, and no occurrence of
  the string `drat-trim` anywhere in the tree. The comparison now runs, and the
  result is more interesting than the claim: of 36 perturbed proofs the two
  agree on 33, and all 3 splits are proofs `drat-trim` reports as VERIFIED and
  this checker rejects. `drat-trim` checks backwards and reports "304 of 403
  lemmas in core" on `uuf100-01`; a corrupted step among the other 99 is never
  examined. Zero splits are the direction that would matter, and `repro.py`
  fails the run if one appears.
- **"96 tests, 87% coverage, both gated in CI"** overstated the second half.
  The gate is a floor of 80%; 87% is a snapshot. Both are now stated as what
  they are.
- The old project's name reached users through raised text: `_native_check`
  interpolated a local named `sable_native` into four error messages. The
  `lits.py` and `cnf.py` module docstrings documented a solver's propagation
  hot loop, and `checker.rs` — whose module doc ships to docs.rs — opened by
  citing a measurement of that solver. None of it is in this package.
- The release workflow now runs the test suite on the tagged commit and refuses
  a tag that names a different version than the one being built. Previously
  `release.yml` ran only `build` and `twine check`, and `ci.yml` does not
  trigger on tags — so no test ran on the released ref. Combined with
  `skip-existing`, tagging without bumping the version built the old version,
  PyPI skipped it as already present, and the workflow reported success.
- `build-system.requires` asked for `setuptools>=68` while the PEP 639 `license`
  expression needs 77. Latent, and only ever visible in someone else's
  environment.
- `[project.urls]` gained `Issues`, `Changelog`, `Security` and
  `Documentation`; it previously had two keys pointing at the same URL.

### Known

- `bench/repro.py` needs a solver on `PATH` (CaDiCaL or kissat) to obtain
  proofs, and `drat-trim` for the cross-check. It reports what it found rather
  than failing, but a run without them measures less than the README quotes.
- CaDiCaL cannot parse SATLIB files as distributed — it stops at the trailing
  `%`, as PySAT does — so `repro.py` re-serialises through this package's own
  parser before handing formulas to solvers, guarded by the header check.

## [0.1.3] — 2026-09-01

### Added

- `tests/test_differential.py`, and a CI job that makes it run. The claim in
  the README, `SECURITY.md` and both Rust documents is that the Python and Rust
  checkers are differentially tested against each other on acceptances *and*
  rejections. Nothing that ran did so: both comparisons sat behind
  `skipUnless(native_available())`, evaluated at import time before anything can
  register a checker. They skipped on every run, so the Rust `Checker` had never
  once been compared against `DRATChecker`. The new suite compares them across a
  150-instance random sweep plus hand-written accept and reject cases, and the
  CI job fails if the tests skip.
- `native_implementation()`, which reports which checker is actually in use —
  `dratify_native` otherwise wins silently over an explicitly registered module.
- `CheckResult` and `parse_proof` are now exported from the package root. The
  first is the return type of `check_proof`, and the package ships `py.typed`,
  so it could not previously be annotated without reaching into `dratify.proof`.

### Fixed

- **Unbounded allocation from one header line.** `p cnf 99999999999 0` sized the
  checker's watch and value arrays and asked for hundreds of gigabytes before a
  clause was read. The same held for an arbitrary proof literal. Both are now
  bounded by what the input could describe, and rejected with the offending line
  and value named. A proof may still introduce fresh variables — that is what
  RAT is for. `SECURITY.md` rated this High and nothing tested it.
- **`ProofWriter.add` corrupted an empty clause written from a generator.** The
  parameter is annotated `Iterable[int]` but the generator was consumed by the
  join and then tested for emptiness while exhausted — always truthy — so the
  empty clause was written as `" 0\n"` with a leading space.
- **`register_native` trusted whatever it was handed.** It checked only for a
  `check_proof` attribute, then unpacked a fixed 10-tuple, so a version skew
  surfaced as `not enough values to unpack` raised from inside a checker: an
  exception a caller cannot distinguish from a verdict. The result shape is now
  validated, and a module reporting a valid refutation that never derived the
  empty clause is refused outright.
- Corrected the install instructions. The module docstring told users to run
  `pip install dratify[native]`; no such extra exists, so pip warned and
  installed nothing. The working route is `pip install "cdclkit[native]"` plus
  `register_native()`, which is what the error message now says too.

## [0.1.2] — 2026-08-29

### Changed

- README corrections reach the package pages: both READMEs point at the
  published packages, and a stale performance claim was removed.
- The native checker may be supplied by another package. `cdclkit-native`
  embeds this crate and registers itself, so installing a proof checker never
  requires a Rust toolchain.

### Added

- `AGENTS.md`, and a README section saying who needs this package and when.
- The checker gained its own tests — 12 to 71 — and a statement-coverage gate
  using the standard library's `trace` module, so the zero-dependency promise
  holds for the checks as well as the package.
- A security policy, and every GitHub Action pinned to a commit SHA with
  Dependabot to keep the pins fresh.

## [0.1.1] — 2026-08-29

### Fixed

- `Cargo.lock` kept in step with the version, and the PyPI publish step made
  idempotent so re-running a release does not fail on an already-uploaded file.
- The crates.io publish step is idempotent: it checks whether the version is
  already on the index before attempting to publish.

## [0.1.0] — 2026-08-29

Initial release: a DRAT/DRUP proof checker that installs anywhere.

- Forward checking of RUP and RAT steps against a DIMACS CNF, with deletion
  applied by default and unit deletions ignored deliberately.
- A DIMACS parser that accepts the SATLIB files in the wild, including the
  trailing `%` that some standard tools reject.
- Zero dependencies, pure Python, plus an optional Rust crate implementing the
  same rules.
- Tokenless publishing to both registries via Trusted Publishing.

[Unreleased]: https://github.com/carlok/dratify/compare/v0.2.0...HEAD
[0.2.0]: https://github.com/carlok/dratify/compare/v0.1.11...v0.2.0
[0.1.11]: https://github.com/carlok/dratify/compare/v0.1.10...v0.1.11
[0.1.10]: https://github.com/carlok/dratify/compare/v0.1.9...v0.1.10
[0.1.9]: https://github.com/carlok/dratify/compare/v0.1.8...v0.1.9
[0.1.8]: https://github.com/carlok/dratify/compare/v0.1.7...v0.1.8
[0.1.7]: https://github.com/carlok/dratify/compare/v0.1.6...v0.1.7
[0.1.6]: https://github.com/carlok/dratify/compare/v0.1.5...v0.1.6
[0.1.5]: https://github.com/carlok/dratify/compare/v0.1.4...v0.1.5
[0.1.4]: https://github.com/carlok/dratify/compare/v0.1.3...v0.1.4
[0.1.3]: https://github.com/carlok/dratify/compare/v0.1.2...v0.1.3
[0.1.2]: https://github.com/carlok/dratify/compare/v0.1.1...v0.1.2
[0.1.1]: https://github.com/carlok/dratify/compare/v0.1.0...v0.1.1
[0.1.0]: https://github.com/carlok/dratify/releases/tag/v0.1.0
