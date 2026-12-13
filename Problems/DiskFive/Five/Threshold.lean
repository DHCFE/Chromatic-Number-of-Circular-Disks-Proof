import Problems.DiskFive.Five.ThresholdStatement
import Problems.DiskFive.Five.Solution
import Problems.DiskFive.Critical

/-!
A direct consequence of finite supercritical witnesses. Between an open
disk and its closure, any choice of boundary points has the same answer
to the question of being exactly five-chromatic, for radii in [0,1].
-/
namespace Problems.DiskFive.Five

open Problems.DiskFive.Statement Problems.DiskFive.CriticalStatement
open Problems.DiskFive.Five.ThresholdStatement

private noncomputable def shift (o p : Point) : Point := (p.1 + o.1, p.2 + o.2)

private theorem shift_norm (o p : Point) : sqDist (shift o p) o = sqDist p (0,0) := by
  simp [shift, sqDist]

private theorem shift_dist (o p q : Point) :
    sqDist (shift o p) (shift o q) = sqDist p q := by
  simp [shift, sqDist]

private theorem subcritical {R : ℝ} (hr : 0 ≤ R) (hle : R ≤ critical) (o : Point) :
    Colorable 4 (Closed o R) := by
  have hs : 0 < 1 / Real.sqrt 3 := one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have he : (1 / Real.sqrt 3)^2 = 1/3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hsq : R^2 ≤ 4/3 - 1 / Real.sqrt 3 := by
    rw [← Critical.critical_data.2.2]
    exact pow_le_pow_left₀ hr hle 2
  obtain ⟨c, hc⟩ := Lower.CriticalClosed _ hs he o
  refine ⟨c, ?_⟩
  intro p q hp hq
  exact hc p q (le_trans hp hsq) (le_trans hq hsq)

private theorem supercritical (hs : SharpFinite) {R : ℝ} (hr : critical < R) (o : Point) :
    ¬ Colorable 4 (Open o R) := by
  obtain ⟨n, p, _, hn, r, hr₀, hr₁, hfit⟩ := hs R hr
  have hsq : r^2 < R^2 := by nlinarith only [hr₀, hr₁]
  have hi (i : Fin n) : Open o R (shift o (p i)) := by
    unfold Open
    rw [shift_norm]
    exact (hfit i).trans_lt hsq
  rintro ⟨c, hc⟩
  obtain ⟨i, j, hd, he⟩ := hn (fun i => c (shift o (p i)))
  exact hc _ _ (hi i) (hi j) ((shift_dist o _ _).trans hd) he

/-- No regularity or symmetry of the chosen part of the boundary is needed. -/
theorem between_disks (hs : SharpFinite) {R : ℝ} (hr : 0 ≤ R) (hr' : R ≤ 1)
    (o : Point) (D : Point → Prop) (h₁ : ∀ p, Open o R p → D p)
    (h₂ : ∀ p, D p → Closed o R p) : ExactlyFive D ↔ critical < R := by
  constructor
  · rintro ⟨_, hn⟩
    by_contra h
    obtain ⟨c, hc⟩ := subcritical hr (le_of_not_gt h) o
    exact hn ⟨c, fun p q hp hq => hc p q (h₂ p hp) (h₂ q hq)⟩
  · intro h
    constructor
    · have hsq : R^2 ≤ 1 := by nlinarith only [hr, hr']
      obtain ⟨c, hc⟩ := UnitClosed o
      exact ⟨c, fun p q hp hq => hc p q (le_trans (h₂ p hp) hsq) (le_trans (h₂ q hq) hsq)⟩
    · rintro ⟨c, hc⟩
      exact supercritical hs h o ⟨c, fun p q hp hq => hc p q (h₁ p hp) (h₁ q hq)⟩

theorem FromSharpFinite : ThresholdStatement.FromSharpFinite := by
  intro hs R hr hr' o
  have inc : ∀ p, Open o R p → Closed o R p := fun _ hp => le_of_lt hp
  exact ⟨between_disks hs hr hr' o _ inc (fun _ h => h),
    between_disks hs hr hr' o _ (fun _ h => h) inc⟩

end Problems.DiskFive.Five
