import Problems.DiskFive.Sharp
import Problems.DiskFive.Algebraic.Bridge
import Problems.DiskFive.Five.Threshold

/-!
The exact chromatic number on the supercritical disks through radius one,
and vertex-critical algebraic witnesses inside every supercritical disk.
-/
namespace Problems.DiskFive.Corollaries

theorem DiskSpectrum : Five.ThresholdStatement.DiskSpectrum :=
  Five.FromSharpFinite Sharp.SharpFinite

theorem SharpAlgebraic : Algebraic.Statement.SharpAlgebraic :=
  Algebraic.SharpAlgebraicBridge Transfer.AlgebraicDiskTransfer Extension.ExtendWeak
    Forest.sampling_bridge (Forest.forest_of_endpoint Forest.endpoint)
    Topology.forest_approximation Components.NoLimitCovers

/-- Replay both additional conclusions together. -/
theorem Results : Five.ThresholdStatement.DiskSpectrum ∧ Algebraic.Statement.SharpAlgebraic :=
  ⟨DiskSpectrum,SharpAlgebraic⟩

end Problems.DiskFive.Corollaries
