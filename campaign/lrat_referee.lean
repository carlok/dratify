/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Carlo Perassi. Licensed under the Apache License 2.0.

Asks the LRAT checker in Lean's standard library about certificates.

    lean --run campaign/lrat_referee.lean LIST

LIST has a line for each pair of files, `cnf<TAB>lrat`, and so has the output:
`UNSAT`, `REJECTED` or `ERROR ...`, a tab, and the certificate's path.

`LRAT.check` is verified: `LRAT.check_sound` says that when it returns true, the
formula it was given is unsatisfiable. What has to be trusted besides Lean is the
reading of the DIMACS file below. Needs Lean 4.35 or later.
-/
import Std.Tactic.BVDecide.LRAT

open Std.Sat Std.Tactic.BVDecide

def readCnf (path : System.FilePath) : IO (CNF Nat) := do
  let mut clauses : Array (CNF.Clause Nat) := #[]
  let mut clause : List (Nat × Bool) := []
  for line in (← IO.FS.readFile path).splitOn "\n" do
    if line.startsWith "c" || line.startsWith "p" then continue
    for token in line.splitOn " " do
      if token.isEmpty then continue
      let some d := token.toInt? | throw <| .userError s!"bad token {token}"
      if d == 0 then
        clauses := clauses.push (.ofLiterals clause.reverse)
        clause := []
      else
        clause := (d.natAbs - 1, decide (d > 0)) :: clause
  unless clause.isEmpty do throw <| .userError "the last clause has no 0"
  return ⟨clauses⟩

def verdict (cnf lrat : String) : IO String := do
  try
    let formula ← readCnf cnf
    let proof ← LRAT.loadLRATProof lrat
    return if LRAT.check proof formula then "UNSAT" else "REJECTED"
  catch e => return s!"ERROR {e}"

def main (args : List String) : IO UInt32 := do
  let [list] := args | IO.eprintln "usage: lrat_referee LIST"; return 2
  for line in (← IO.FS.readFile list).splitOn "\n" do
    if line.isEmpty then continue
    let [cnf, lrat] := line.splitOn "\t" | IO.eprintln s!"bad line {line}"; return 2
    IO.println s!"{← verdict cnf lrat}\t{lrat}"
  return 0
