import Problems.DiskFive.Topology.ForestStatement

/-!
Elementary compact-limit facts. A witness of positive measure within a
shrinking distance from every approximating point puts each limit point
in the support of the restricted measure, including singleton limits.
-/
open Set Filter Topology TopologicalSpace MeasureTheory
open Problems.DiskFive.CoverStatement

namespace Problems.DiskFive.Topology

lemma annulus_closed : IsClosed annulus :=
  (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

lemma annulus_compact : IsCompact annulus := by
  apply (isCompact_closedBall (0:ℂ) (3/4)).of_isClosed_subset annulus_closed
  intro z hz
  simpa only [Metric.mem_closedBall,dist_zero_right] using hz.2

lemma annulus_limit {K : ℕ → NonemptyCompacts ℂ} {L : NonemptyCompacts ℂ}
    (hlim : Tendsto K atTop (𝓝 L)) (h : ∀ n, (K n : Set ℂ) ⊆ annulus) :
    (L : Set ℂ) ⊆ annulus :=
  (NonemptyCompacts.isClosed_subsets_of_isClosed annulus_closed).mem_of_tendsto
    hlim (Eventually.of_forall h)

lemma support_of_witnesses (μ : Measure ℂ) (P : Set ℂ)
    {K : ℕ → NonemptyCompacts ℂ} {L : NonemptyCompacts ℂ}
    (hlim : Tendsto K atTop (𝓝 L))
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    (hw : ∀ n z, z ∈ K n → ∃ y, dist z y ≤ 2*t n ∧ 0 < μ (Metric.ball y (t n) ∩ P)) :
    (L : Set ℂ) ⊆ (μ.restrict P).support := by
  intro x hx
  apply (Measure.mem_support_iff_forall x).mpr
  intro U hU
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hU
  have hn : ∀ᶠ n in atTop, ((K n : Set ℂ) ∩ Metric.ball x (r/2)).Nonempty :=
    hlim.eventually ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen
      Metric.isOpen_ball).mem_nhds ⟨x,hx,Metric.mem_ball_self (half_pos hr)⟩)
  obtain ⟨n,⟨z,hz,hzx⟩,htn⟩ :=
    (hn.and (ht.eventually (gt_mem_nhds (show 0 < r/8 by positivity)))).exists
  obtain ⟨y,hzy,hpos⟩ := hw n z hz
  have hsub : Metric.ball y (t n) ⊆ U := by
    intro a ha
    apply hball
    change dist a x < r
    change dist z x < r/2 at hzx
    change dist a y < t n at ha
    rw [dist_comm z y] at hzy
    linarith [dist_triangle a y z,dist_triangle a z x]
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rwa [Measure.restrict_apply measurableSet_ball]

end Problems.DiskFive.Topology
