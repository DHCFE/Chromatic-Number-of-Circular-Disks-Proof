import Problems.DiskFive.CoverStatement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-!
A fine polar grid on the annulus. A full turn is four angle units. The
distance conclusion uses the exact quarter-turn chord squared, 9/8.
-/
namespace Problems.DiskFive.PolarGrid

open Set Metric CoverStatement

private noncomputable def polar (r u : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((↑(u * (Real.pi / 2)) : ℂ) * Complex.I)

private theorem polar_norm (r u : ℝ) (hr : 0 ≤ r) : ‖polar r u‖ = r := by
  rw [polar, norm_mul, Complex.norm_of_nonneg hr, Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem polar_turn (r : ℝ) : polar r 4 = polar r 0 := by
  unfold polar
  rw [show (4:ℝ)*(Real.pi/2) = 2*Real.pi by ring]
  simp [Complex.exp_two_pi_mul_I]

private theorem outer_chord (u v : ℝ) (hlo : 1 ≤ v-u) (hhi : v-u ≤ 3) :
    9/8 ≤ (dist (polar (3/4) u) (polar (3/4) v))^2 := by
  have hπ : 0 ≤ Real.pi/2 := by linarith only [Real.pi_pos]
  have hc : Real.cos (v * (Real.pi/2) - u * (Real.pi/2)) ≤ 0 := by
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    · linarith only [mul_le_mul_of_nonneg_right hlo hπ]
    · linarith only [mul_le_mul_of_nonneg_right hhi hπ]
  rw [Real.cos_sub] at hc
  simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, polar, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul,
    sub_zero, add_zero]
  linarith only [hc, Real.sin_sq_add_cos_sq (u*(Real.pi/2)), Real.sin_sq_add_cos_sq (v*(Real.pi/2))]

private noncomputable def chart (q : ℝ × ℝ) : ℂ := polar (49/100 + 13/50*q.1) q.2

private theorem chart_continuous : Continuous chart := by
  have hr : Continuous (fun q : ℝ × ℝ => (49:ℝ)/100 + 13/50*q.1) :=
    continuous_const.add (continuous_const.mul continuous_fst)
  have ht : Continuous (fun q : ℝ × ℝ => q.2*(Real.pi/2)) :=
    continuous_snd.mul continuous_const
  exact (Complex.continuous_ofReal.comp hr).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ht).mul continuous_const))

private def domain : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 4

private noncomputable def node (n r j : ℕ) : ℝ × ℝ := ((r:ℝ)/n, (j:ℝ)/n)

private theorem node_mem {n : ℕ} (hn : 0 < (n:ℝ)) {r j : ℕ} (hr : r ≤ n)
    (hj : j ≤ 4*n) : node n r j ∈ domain := by
  refine ⟨⟨div_nonneg (Nat.cast_nonneg _) hn.le, (div_le_iff₀ hn).mpr ?_⟩,
    ⟨div_nonneg (Nat.cast_nonneg _) hn.le, (div_le_iff₀ hn).mpr ?_⟩⟩
  · rw [one_mul]
    exact_mod_cast hr
  · exact_mod_cast hj

private theorem chart_mem {p : ℝ × ℝ} (hp : p ∈ domain) : chart p ∈ annulus := by
  have h1 : 0 ≤ p.1 := hp.1.1
  have h2 : p.1 ≤ 1 := hp.1.2
  have h0 : 0 ≤ 49/100 + 13/50 * p.1 := by linarith only [h1]
  unfold annulus
  simp only [mem_ofPred_eq, chart, polar_norm _ _ h0]
  constructor <;> linarith only [h1, h2]

private theorem step {n : ℕ} (hn : 0 < (n:ℝ)) {ε : ℝ} (he : 1 < ε*n)
    (i j : ℕ) (h1 : i ≤ j+1) (h2 : j ≤ i+1) : dist ((i:ℝ)/n) ((j:ℝ)/n) < ε := by
  rw [Real.dist_eq, ← sub_div, abs_lt, lt_div_iff₀ hn, div_lt_iff₀ hn]
  have hi : (i:ℝ) ≤ (j:ℝ) + 1 := by exact_mod_cast h1
  have hj : (j:ℝ) ≤ (i:ℝ) + 1 := by exact_mod_cast h2
  constructor <;> linarith only [he, hi, hj]

/-- A n-by-4n polar grid, including a duplicate final column. -/
structure Grid (n : ℕ) (δ : ℝ) (Z : ℕ → ℕ → ℂ) : Prop where
  mem : ∀ r, r ≤ n → ∀ j, j ≤ 4*n → Z r j ∈ annulus
  seam : ∀ r, Z r (4*n) = Z r 0
  inner : ∀ j, ‖Z 0 j‖ = 49/100
  near : ∀ r s i j, r ≤ n → s ≤ n → i ≤ 4*n → j ≤ 4*n →
    r ≤ s+1 → s ≤ r+1 → i ≤ j+1 → j ≤ i+1 → dist (Z r i) (Z s j) < δ
  far : ∀ i j, i+n ≤ j → j ≤ i+3*n → 9/8 ≤ (dist (Z n i) (Z n j))^2

theorem exists_grid {δ : ℝ} (hd : 0 < δ) : ∃ n : ℕ, 2 ≤ n ∧ ∃ Z, Grid n δ Z := by
  have hc : IsCompact domain := isCompact_Icc.prod isCompact_Icc
  obtain ⟨ε, he, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous chart_continuous.continuousOn) δ hd
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (1 / ε))
  obtain ⟨hn1, hn2⟩ := max_lt_iff.mp hn
  have hn0 : 0 < (n:ℝ) := by linarith only [hn1]
  have hns : 2 ≤ n := by exact_mod_cast (show (1:ℝ) < n from hn1)
  have hε : 1 < ε*n := by
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp hn2
  let Z := fun r j => chart (node n r j)
  refine ⟨n, hns, Z, ?_⟩
  constructor
  · intro r hr j hj
    exact chart_mem (node_mem hn0 hr hj)
  · intro r
    simp only [Z, node, chart, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, zero_div,
      mul_div_cancel_right₀ _ hn0.ne', polar_turn]
  · intro j
    simp only [Z, node, chart, Nat.cast_zero, zero_div, mul_zero, add_zero]
    exact polar_norm _ _ (by norm_num)
  · intro r s i j hr hs hi hj h1 h2 h3 h4
    apply hclose _ (node_mem hn0 hr hi) _ (node_mem hn0 hs hj)
    rw [Prod.dist_eq]
    exact max_lt (step hn0 hε _ _ h1 h2) (step hn0 hε _ _ h3 h4)
  · intro i j h1 h2
    have hi : (i:ℝ) + n ≤ (j:ℝ) := by exact_mod_cast h1
    have hj : (j:ℝ) ≤ (i:ℝ) + 3*n := by exact_mod_cast h2
    simp only [Z, node, chart, div_self hn0.ne', mul_one, show (49:ℝ)/100+13/50=3/4 by norm_num]
    apply outer_chord
    · rw [← sub_div, le_div_iff₀ hn0]
      linarith only [hi]
    · rw [← sub_div, div_le_iff₀ hn0]
      linarith only [hj]

end Problems.DiskFive.PolarGrid
