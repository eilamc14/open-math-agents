import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

open Std.Sat Std.Tactic.BVDecide

def readCNF (file : String) : IO (CNF Nat) := do
  let rows := (← IO.FS.readFile file).splitOn "\n"
  let mut result : CNF Nat := .empty
  for row in rows.drop 1 do
    unless row.isEmpty do
      let values ← (row.splitOn " ").mapM (fun text =>
        match text.toInt? with
        | some i => pure i
        | none => throw (IO.userError s!"invalid integer {text}"))
      unless values.getLast? == some 0 do
        throw (IO.userError "missing clause terminator")
      result := result.add (values.dropLast.map (fun i => (i.natAbs - 1, i > 0)))
  return result

def main (args : List String) : IO Unit := do
  let [formula, proof] := args | throw (IO.userError "usage: CheckLRAT formula.cnf proof.lrat")
  let cnf ← readCNF formula
  let .ok actions := LRAT.parseLRATProof (← IO.FS.readBinFile proof)
    | throw (IO.userError "invalid LRAT data")
  if LRAT.check actions cnf then
    IO.println s!"VERIFIED {cnf.clauses.size} clauses, {actions.size} LRAT steps"
  else
    throw (IO.userError "LRAT check failed")
