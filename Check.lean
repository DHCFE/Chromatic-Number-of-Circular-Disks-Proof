import Lean
import Problems.DiskFive.Release.Bundle

open Problems.DiskFive

-- Check the goals directly against the definitions in the statement files.
example : Statement.Main := Solution.Main
example : CriticalStatement.SharpThreshold := Sharp.SharpThreshold
example : CriticalStatement.SharpInf := Sharp.SharpInf
example : Algebraic.Statement.SharpAlgebraic := Corollaries.SharpAlgebraic
example : Five.ThresholdStatement.DiskSpectrum := Corollaries.DiskSpectrum
example : Statement.Semicircle := Solution.Semicircle

#print Problems.DiskFive.Statement.Main
#print Problems.DiskFive.CriticalStatement.SharpThreshold
#print axioms Problems.DiskFive.Release.Bundle

run_cmd
  let names ← Lean.collectAxioms ``Problems.DiskFive.Release.Bundle
  let permitted : List Lean.Name := [`propext, `Classical.choice, `Quot.sound]
  for ax in names do
    unless permitted.contains ax do
      throwError "Unexpected axiom: {ax}"
