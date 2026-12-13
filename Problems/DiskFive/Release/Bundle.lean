import Problems.DiskFive.Solution
import Problems.DiskFive.Corollaries
import Problems.DiskFive.Five.Borel
import Problems.DiskFive.WeakSpectrum
import Problems.DiskFive.Windows

/-!
One export for readers who want to inspect all the main statements in a
single proof object. The original fixed targets are also checked directly
by scripts/lab verify. The proofs are developed in the imported modules.
-/
namespace Problems.DiskFive.Release

theorem Bundle :
    Statement.Main ∧
    CriticalStatement.SharpFinite ∧
    CriticalStatement.SharpThreshold ∧
    CriticalStatement.SharpInf ∧
    Algebraic.Statement.SharpAlgebraic ∧
    Lower.BorelStatement.ClosedBorel ∧
    Five.BorelStatement.UnitBorel ∧
    Five.ThresholdStatement.DiskSpectrum ∧
    WeakStatement.WeakThreshold ∧
    Statement.Semicircle ∧
    WindowStatement.SearchCriterion :=
  ⟨Solution.Main, Sharp.SharpFinite, Sharp.SharpThreshold, Sharp.SharpInf,
   Corollaries.SharpAlgebraic, Lower.ClosedBorel, Five.UnitBorel,
   Corollaries.DiskSpectrum, Weak.WeakThreshold, Solution.Semicircle,
   Windows.SearchCriterion⟩

end Problems.DiskFive.Release
