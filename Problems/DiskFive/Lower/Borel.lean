import Problems.DiskFive.Lower.BorelDisk
import Problems.DiskFive.Lower.BorelStatement

/-! Borel and weak lower bounds in the complex-plane interface. -/
namespace Problems.DiskFive.Lower

open OAI.EuclideanFiveColor Problems.DiskFive.CriticalStatement

theorem ClosedBorel : BorelStatement.ClosedBorel := BorelCore.disk

theorem WeakSubcritical : BorelStatement.WeakSubcritical := by
  intro R hr
  obtain ⟨d, hd, hp⟩ := ClosedBorel 0
  refine ⟨d, hd, Filter.Eventually.of_forall ?_⟩
  intro p hx hy
  rw [Metric.mem_ball, dist_eq_norm] at hx hy
  exact hp _ _ (hx.le.trans hr) (hy.le.trans hr) (by simp)

end Problems.DiskFive.Lower
