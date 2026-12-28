# dratify

**Check DRAT/DRUP proofs of unsatisfiability.** No dependencies.

```bash
cargo add dratify
```

Source: [github.com/carlok/dratify](https://github.com/carlok/dratify)

A SAT solver that answers "unsatisfiable" is asking to be trusted. A DRAT proof
is how it stops asking: the solver logs every clause it derives, and a checker
that shares no code with it replays the log and confirms the empty clause
really follows.

```rust
use dratify::{Checker, Lit};

// (a ∨ b) (a ∨ ¬b) (¬a ∨ b) (¬a ∨ ¬b) — unsatisfiable.
// Doubled-index encoding: variable v has literals 2v and 2v+1.
let formula: Vec<Vec<Lit>> = vec![vec![0, 2], vec![0, 3], vec![1, 2], vec![1, 3]];

let mut c = Checker::new(2, &formula, true, true);
assert!(c.check_step(false, &[0]));  // "a" is RUP
assert!(c.check_step(false, &[]));   // and then so is the empty clause
```

## What it checks

- **RUP** (reverse unit propagation), the common case.
- **RAT** (resolution asymmetric tautology), the rule that puts the "A" in
  DRAT: `C` is RAT on pivot `p` when for every clause `D` containing `~p` the
  resolvent `C ∪ (D \ {~p})` is RUP.
- **Deletion**, applied by default. Deletion is monotone-safe for RUP; RAT is
  not monotone, so RAT steps are checked against exactly the clauses present.
  A deletion is ignored, and counted in `ignored_deletions`, when the clause
  (read as a set) has at most one literal, is not in the database, or is unit
  under the root assignment: exactly one literal true and the rest false,
  which is what a reason clause looks like. Once the root assignment is in
  conflict, every deletion is ignored.

Checking is **forward**: every step is verified in order rather than working
backwards from the empty clause, so a corrupted step is caught where it occurs.

## LRAT certificates

`Checker::with_lrat` checks the same way and writes down why each step holds, as
LRAT, which a verified checker can check in turn. `take_lrat` gives the text.

```rust
use dratify::Checker;

let formula = vec![vec![0, 2], vec![0, 3], vec![1, 2], vec![1, 3]];
let mut c = Checker::with_lrat(2, &formula, true, true, &[], &[]);
assert!(c.check(&[(false, vec![0]), (false, vec![])]).ok);
assert_eq!(c.take_lrat(), "5 1 0 1 2 0\n6 0 5 3 4 0\n");
```

Clauses go by their place in the DIMACS file. The last two arguments have the places
of those the parser left out, such as tautologies, and of those it took a repeated
literal from.

## Companion Python package

This crate is the accelerator behind the [`dratify`](https://pypi.org/project/dratify/)
Python package, which ships an *independent* pure-Python implementation of the
same checker and reaches this one through its `register_native()` seam --
[`cdclkit-native`](https://pypi.org/project/cdclkit-native/) embeds this crate
and supplies it. The two are differentially tested against each other on
rejections as well as acceptances — proof checking is the one domain where two
implementations agreeing is itself the evidence.

## Licence

Apache-2.0.
