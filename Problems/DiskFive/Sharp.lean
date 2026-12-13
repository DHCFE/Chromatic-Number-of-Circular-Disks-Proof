import Problems.DiskFive.Bridge
import Problems.DiskFive.Components
import Problems.DiskFive.Extension.Solution
import Problems.DiskFive.Forest.Bridge
import Problems.DiskFive.Forest.Endpoint
import Problems.DiskFive.Forest.Forest
import Problems.DiskFive.Topology.Approximation
import Problems.DiskFive.Transfer.Solution

/-!
Assembly of the six inputs to the upper bound, with no remaining
hypotheses. The equality cases in the threshold and infimum statements
use the closed-disk four-coloring in Lower.Solution.
-/
namespace Problems.DiskFive.Sharp

theorem SharpOpen : CriticalStatement.SharpOpen :=
  Bridge.OpenBridge Transfer.DiskTransfer Extension.ExtendWeak
    Forest.sampling_bridge (Forest.forest_of_endpoint Forest.endpoint)
    Topology.forest_approximation Components.NoLimitCovers

theorem SharpFinite : CriticalStatement.SharpFinite :=
  Critical.SharpFinite SharpOpen

theorem SharpThreshold : CriticalStatement.SharpThreshold :=
  Critical.SharpThreshold SharpFinite

theorem SharpInf : CriticalStatement.SharpInf :=
  Critical.SharpInf SharpThreshold

/-- One replay target containing all four radius conclusions. -/
theorem ExactResults :
    CriticalStatement.SharpOpen ∧ CriticalStatement.SharpFinite ∧
    CriticalStatement.SharpThreshold ∧ CriticalStatement.SharpInf :=
  ⟨SharpOpen,SharpFinite,SharpThreshold,SharpInf⟩

end Problems.DiskFive.Sharp
