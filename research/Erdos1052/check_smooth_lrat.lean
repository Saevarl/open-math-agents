import Std.Tactic.BVDecide.LRAT

/-! Verify the unsatisfiability certificate for one generated balance formula. -/
open Std.Sat Std.Tactic.BVDecide

private def readCNF (path : System.FilePath) : IO (CNF Nat) := do
  let lines ← IO.FS.lines path
  let some header := lines[0]? | throw (IO.userError "missing DIMACS header")
  let ["p", "cnf", v, c] := header.splitOn " " | throw (IO.userError "invalid header")
  let some vars := v.toNat? | throw (IO.userError "invalid variable count")
  let some count := c.toNat? | throw (IO.userError "invalid clause count")
  if lines.size != count+1 then throw (IO.userError "wrong clause count")
  let mut cnf := CNF.emptyWithCapacity count
  for line in lines[1:] do
    let "0" :: reversed := (line.splitOn " ").reverse | throw (IO.userError "unterminated clause")
    let mut clause := []
    for token in reversed do
      let some literal := token.toInt? | throw (IO.userError "malformed literal")
      if literal == 0 || literal.natAbs > vars then throw (IO.userError "invalid literal")
      clause := (literal.natAbs-1, decide (literal>0)) :: clause
    cnf := cnf.add clause
  return cnf

def main (args : List String) : IO Unit := do
  let [formula, certificate] := args | throw (IO.userError "expected a DIMACS and an LRAT file")
  let cnf ← readCNF formula
  let proof ← LRAT.loadLRATProof certificate
  unless LRAT.check proof cnf do throw (IO.userError "LRAT verification failed")
  IO.println "verified"
