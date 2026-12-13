import Problems.DiskFive.Forest.Statement
import Problems.DiskFive.SharpGeometry

/-!
Geometric facts for the forest step. All angles here are real lifts.
The visible interval need only be large enough to apply PairedSwitch.
-/

noncomputable section
namespace Problems.DiskFive.Forest.Step

open Set SharpGeometryStatement

private lemma norm_dir (t : ℝ) : ‖dir t‖ = 1 := Circle.norm_coe _

private lemma add_dir (a b : ℝ) : dir (a + b) = dir a * dir b := by
  simp [dir, Circle.exp_add]

private lemma real_dir (t : ℝ) : (dir t).re = Real.cos t := by
  simp [dir, Circle.coe_exp, Complex.exp_mul_I, Complex.cos_ofReal_re]

private lemma norm_of_sum (x : ℂ) (t : ℝ) :
    ‖x + dir ((-x).arg + t)‖ ^ 2 = 1 + ‖x‖^2 - 2*‖x‖*Real.cos t := by
  have he : (‖x‖ : ℂ) * dir (-x).arg = -x := by
    simpa only [dir, Circle.coe_exp, norm_neg] using Complex.norm_mul_exp_arg_mul_I (-x)
  have h : x + dir ((-x).arg + t) = dir (-x).arg * (dir t - (‖x‖ : ℂ)) := by
    rw [add_dir, mul_sub, mul_comm _ (‖x‖ : ℂ), he]
    abel
  rw [h, norm_mul, norm_dir, one_mul]
  have hu : ‖dir t‖ ^ 2 = 1 := by rw [norm_dir, one_pow]
  rw [Complex.sq_norm] at hu ⊢
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, real_dir] at hu ⊢
  linarith only [hu]

private lemma pi6 {H s R : ℝ} (hp : Parameters H s R) :
    Real.cos (Real.pi/6) = H := by
  rw [Real.cos_pi_div_six]
  apply (sq_eq_sq₀ (by positivity) hp.1.le).mp
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), hp.2.1]

private lemma parameter_bounds {H s R : ℝ} (hp : Parameters H s R) :
    866/1000 < H ∧ H < 867/1000 ∧ 3/4 < R^2 ∧ 3/4 < R ∧ R < 87/100 := by
  obtain ⟨hh, hh2, hs, hr, hr1, hr2⟩ := hp
  have hl : 866/1000 < H := by nlinarith only [hh, hh2]
  have hu : H < 867/1000 := by nlinarith only [hh, hh2]
  have hr3 : 3/4 < R^2 := by linarith only [hu, hs, hr1]
  exact ⟨hl, hu, hr3, by nlinarith only [hr, hr3], by nlinarith only [hr2]⟩

lemma annulus_lt {H s R : ℝ} (hp : Parameters H s R) {x : ℂ}
    (hx : x ∈ CoverStatement.annulus) : ‖x‖ < R :=
  lt_of_le_of_lt hx.2 (parameter_bounds hp).2.2.2.1

/-- The symmetric directions forming an angle of π/3 at the inward radial
direction can both be used, even at radius 1/4. -/
lemma has_pair {H s R : ℝ} (hp : Parameters H s R) {x : ℂ}
    (hl : 1/4 ≤ ‖x‖) (hu : ‖x‖ < R) :
    ∃ u : ℝ, Visible R x u ∧ Visible R x (u + κ) := by
  obtain ⟨hh, hh', hr, _, hr'⟩ := parameter_bounds hp
  have hsq : (‖x‖ - H)^2 < (7/10)^2 := by
    have hpos : 0 < 7/10 + (‖x‖ - H) := by linarith only [hl, hh']
    have hneg : 0 < 7/10 - (‖x‖ - H) := by linarith only [hu, hr', hh]
    linarith only [mul_pos hpos hneg]
  have hdir (u : ℝ) (hc : Real.cos u = H) : Visible R x ((-x).arg + u) := by
    apply (sq_lt_sq₀ (norm_nonneg _) hp.2.2.2.1.le).mp
    rw [norm_of_sum, hc]
    linarith only [hsq, hr, hp.2.1]
  refine ⟨(-x).arg + -(Real.pi/6), hdir _ (by rw [Real.cos_neg, pi6 hp]), ?_⟩
  rw [show (-x).arg + -(Real.pi/6) + κ = (-x).arg + Real.pi/6 by unfold κ; ring]
  exact hdir _ (pi6 hp)

lemma next_pair {H s R : ℝ} (hp : Parameters H s R) {x : ℂ}
    (hx : x ∈ CoverStatement.annulus) {t : ℝ} (ht : Visible R x t) :
    ∃ u : ℝ, Visible R (x + dir t) u ∧ Visible R (x + dir t) (u + κ) := by
  apply has_pair hp _ ht
  have h := norm_sub_norm_le (dir t) (-x)
  rw [norm_dir, norm_neg, sub_neg_eq_add, add_comm] at h
  linarith only [hx.2, h]

lemma wide_interval {H s R : ℝ} (hp : Parameters H s R) {x : ℂ}
    (hx : x ∈ CoverStatement.annulus) (hs : ‖x‖ < s) :
    ∃ δ γ : ℝ, κ < γ ∧ ∀ t ∈ Ioo (-γ) γ, Visible R x (t + δ) := by
  obtain ⟨hc, hcu, _, hcs, _⟩ :=
    SharpGeometry.SharpCosine H s R ‖x‖ hp hx.1 (annulus_lt hp hx)
  have hlow : -1 ≤ cosine ‖x‖ R := by linarith only [hc]
  have hhigh : cosine ‖x‖ R ≤ 1 := by linarith only [hcu]
  let γ := Real.arccos (cosine ‖x‖ R)
  refine ⟨(-x).arg, γ, ?_, ?_⟩
  · have h := Real.arccos_lt_arccos hlow (hcs hs) (by norm_num)
    have hpi : Real.arccos (1/2) = κ := by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
      rfl
    rwa [hpi] at h
  · intro t ht
    have ht' : |t| < γ := abs_lt.mpr ht
    have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg t)
      (Real.arccos_le_pi _) ht'
    rw [Real.cos_abs, Real.cos_arccos hlow hhigh] at hcos
    have htpos : 0 < 2*‖x‖ := by linarith only [hx.1]
    have h := (div_lt_iff₀ htpos).mp hcos
    apply (sq_lt_sq₀ (norm_nonneg _) hp.2.2.2.1.le).mp
    rw [add_comm t, norm_of_sum]
    linarith only [h]

private lemma chord (t : ℝ) : ‖dir t - dir (t + κ)‖ ^ 2 = 1 := by
  have he : dir t - dir (t + κ) = dir t * (1 - dir κ) := by rw [add_dir, mul_sub, mul_one]
  rw [he, norm_mul, norm_dir, one_mul]
  have hu : ‖dir κ‖ ^ 2 = 1 := by rw [norm_dir, one_pow]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, real_dir, κ, Real.cos_pi_div_three] at hu ⊢
  linarith only [hu]

private lemma triangle {x y z : ℂ} (hxy : ‖x-y‖ ^ 2 = 1)
    (hyz : ‖y-z‖ ^ 2 = 1) (hzx : ‖z-x‖ ^ 2 = 1) :
    1 ≤ ‖x‖^2 + ‖y‖^2 + ‖z‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    at hxy hyz hzx ⊢
  linarith only [hxy, hyz, hzx, sq_nonneg (x.re + y.re + z.re),
    sq_nonneg (x.im + y.im + z.im)]

lemma small_triangle {H s R : ℝ} (hp : Parameters H s R) {x : ℂ} (t : ℝ)
    (h : ‖x‖ < s) (h₁ : ‖x + dir t‖ < s) (h₂ : ‖x + dir (t + κ)‖ < s) : False := by
  have hs : s ^ 2 = 1/3 := by rw [hp.2.2.1]; linarith only [hp.2.1]
  have hsq (z : ℂ) (hz : ‖z‖ < s) : ‖z‖ ^ 2 < 1/3 := by
    rw [← hs]
    exact (sq_lt_sq₀ (norm_nonneg _) (le_trans (norm_nonneg z) hz.le)).mpr hz
  have htri := triangle (x := x) (y := x + dir t) (z := x + dir (t + κ))
    (by simp [norm_dir]) (by rw [add_sub_add_left_eq_sub]; exact chord t) (by simp [norm_dir])
  linarith only [htri, hsq _ h, hsq _ h₁, hsq _ h₂]

end Problems.DiskFive.Forest.Step
