import Problems.DiskFive.Five.BorelDisk
import Problems.DiskFive.Five.BorelStatement

/-! Genuine Borel and weak five-colorings for disks of radius at most one. -/
namespace Problems.DiskFive.Five

open OAI.EuclideanFiveColor

theorem UnitBorel : BorelStatement.UnitBorel := BorelDisk.disk

theorem WeakThroughOne : BorelStatement.WeakThroughOne := by
  intro R hr
  obtain ⟨d, hd, hp⟩ := UnitBorel 0
  refine ⟨d, hd, Filter.Eventually.of_forall ?_⟩
  intro p hx hy
  rw [Metric.mem_ball, dist_eq_norm] at hx hy
  exact hp _ _ (hx.le.trans hr) (hy.le.trans hr) (by simp)

end Problems.DiskFive.Five
