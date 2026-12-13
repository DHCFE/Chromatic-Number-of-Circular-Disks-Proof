import Problems.DiskFive.Statement
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A finite point set in the closed unit disk fits in a smaller disk precisely when
one open semicircle contains its boundary points. No nonemptiness or
distinctness assumption is needed for this auxiliary theorem.
-/
namespace Problems.DiskFive.Solution

open Problems.DiskFive.Statement

/-- A finite family of conditions valid for all sufficiently small positive
parameters enjoys a common strictly positive bound, also for the empty family. -/
theorem uniformSmall {n : ℕ} (P : Fin n → ℝ → Prop)
    (h : ∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ → P i t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ → ∀ i, P i t := by
  induction n with
  | zero => exact ⟨1, zero_lt_one, fun _ _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a, ha, ha'⟩ := h 0
    obtain ⟨b, hb, hb'⟩ := ih (fun i => P i.succ) (fun i => h i.succ)
    refine ⟨min a b, lt_min ha hb, ?_⟩
    intro t ht ht'
    exact Fin.cases (ha' t ht (le_trans ht' (min_le_left a b)))
      (hb' t ht (le_trans ht' (min_le_right a b)))

private theorem normSq_nonneg (u : Point) : 0 ≤ sqDist u (0, 0) :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem translate_sq (p u : Point) (t : ℝ) :
    sqDist p (t * u.1, t * u.2) = sqDist p (0, 0) +
      t * (t * sqDist u (0, 0) - 2 * dot p u) := by
  simp only [sqDist, dot, sub_zero]
  ring

/-- Move the center along the given direction. A boundary point needs the strict
dot-product hypothesis. For an interior point a bound on the change suffices. -/
private theorem move_inside (p u : Point) (hp : sqDist p (0, 0) ≤ 1)
    (hbd : sqDist p (0, 0) = 1 → 0 < dot p u) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      sqDist p (t * u.1, t * u.2) < 1 := by
  have hu := normSq_nonneg u
  rcases eq_or_lt_of_le hp with he | hi
  · have hd := hbd he
    have hden : 0 < sqDist u (0, 0) + 1 := by linarith only [hu]
    refine ⟨dot p u / (sqDist u (0, 0) + 1), div_pos hd hden, ?_⟩
    intro t ht ht'
    have hs := (le_div_iff₀ hden).mp ht'
    have hneg : t * sqDist u (0, 0) - 2 * dot p u < 0 := by
      linarith only [hs, ht, hd]
    rw [translate_sq, he]
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht hneg)
  · let M := max 1 (sqDist u (0, 0) - 2 * dot p u)
    have hM : 1 ≤ M := le_max_left _ _
    have hden : 0 < M + 1 := by linarith only [hM]
    refine ⟨min 1 ((1 - sqDist p (0, 0)) / (M + 1)),
      lt_min zero_lt_one (div_pos (sub_pos.mpr hi) hden), ?_⟩
    intro t ht ht'
    obtain ⟨ht1, ht2⟩ := le_min_iff.mp ht'
    have hs := (le_div_iff₀ hden).mp ht2
    have hbound : t * sqDist u (0, 0) - 2 * dot p u ≤ M := by
      apply le_trans _ (le_max_right _ _)
      exact sub_le_sub (mul_le_of_le_one_left hu ht1) le_rfl
    rw [translate_sq]
    linarith only [hs, ht, mul_le_mul_of_nonneg_left hbound ht.le]

/-- A common strict distance bound produces a closed disk with positive slack. -/
private theorem fits_of_strict {n : ℕ} (p : Fin n → Point) (c : Point)
    (h : ∀ i, sqDist (p i) c < 1) : Fits p := by
  have hsmall : ∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      sqDist (p i) c ≤ (1 - t)^2 := by
    intro i
    refine ⟨(1 - sqDist (p i) c) / 2, by linarith only [h i], ?_⟩
    intro t _ ht'
    linarith only [ht', sq_nonneg t]
  obtain ⟨δ, hδ, hδ'⟩ := uniformSmall (fun i t => sqDist (p i) c ≤ (1 - t)^2) hsmall
  have ht := lt_min hδ (zero_lt_one : (0 : ℝ) < 1)
  exact ⟨c, 1 - min δ 1, sub_nonneg.mpr (min_le_right _ _), sub_lt_self _ ht,
    hδ' _ ht (min_le_left _ _)⟩

/-- A direction with all required strict dot products suffices. -/
theorem fits_of_dots {n : ℕ} (p : Fin n → Point) (hp : ∀ i, sqDist (p i) (0, 0) ≤ 1)
    (u : Point) (hu : ∀ i, sqDist (p i) (0, 0) = 1 → 0 < dot (p i) u) : Fits p := by
  obtain ⟨δ, hδ, hδ'⟩ :=
    uniformSmall (fun i t => sqDist (p i) (t * u.1, t * u.2) < 1)
      (fun i => move_inside (p i) u (hp i) (hu i))
  exact fits_of_strict p _ (hδ' δ hδ le_rfl)

/-- A smaller covering disk forces strict positivity at each boundary point. -/
theorem inward (p c : Point) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hc : sqDist p c ≤ r^2) (hp : sqDist p (0, 0) = 1) : 0 < dot p c := by
  have hr2 : r^2 < 1 := by
    linarith only [mul_pos (sub_pos.mpr hr') (show 0 < 1 + r by linarith only [hr])]
  have h := translate_sq p c 1
  simp only [one_mul, Prod.mk.eta] at h
  linarith only [h, hp, hc, hr2, normSq_nonneg c]

theorem Semicircle : Statement.Semicircle := by
  intro n p hp
  constructor
  · rintro ⟨c, r, hr, hr', hc⟩
    have hd : ∀ i, sqDist (p i) (0, 0) = 1 → 0 < dot (p i) c :=
      fun i hi => inward (p i) c hr hr' (hc i) hi
    by_cases hzero : c = (0, 0)
    · refine ⟨(1, 0), by simp, ?_⟩
      intro i hi
      have h := hd i hi
      simp [hzero, dot] at h
    · exact ⟨c, hzero, hd⟩
  · rintro ⟨u, _, hu⟩
    exact fits_of_dots p hp u hu

end Problems.DiskFive.Solution
