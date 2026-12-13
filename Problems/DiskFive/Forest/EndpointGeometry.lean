import Problems.DiskFive.Forest.Statement

/-!
A strictly interior configuration of four directions at an endpoint.
After rotating x to the negative real axis, the two outer directions have
cosine (‖x‖ + 1 - s) / 2. The middle pair consists of the angles ± π/6.
All inequalities needed for subsequent independent perturbations are strict.
-/

noncomputable section

namespace Problems.DiskFive.Forest

open Problems.DiskFive.SharpGeometryStatement (Parameters)

private theorem endpoint_angles {H s R t : ℝ} (h : Parameters H s R)
    (hst : s ≤ t) (htr : t < R) :
    ∃ a : ℝ,
      (∀ z : ℝ, Real.cos a ≤ Real.cos z → 1 + t^2 - 2*t*Real.cos z < R^2) ∧
      Real.cos a ≤ Real.cos (a - κ) ∧
      Real.cos a ≤ Real.cos (Real.pi/6) ∧
      (Real.cos a + Real.cos a - t)^2 < R^2 ∧
      (Real.cos a + Real.cos (Real.pi/6) - t)^2 +
        (Real.sin a - Real.sin (Real.pi/6))^2 < R^2 := by
  obtain ⟨hH, hH2, hs, hR, hR2, hu⟩ := h
  have hHl : 866/1000 < H := by nlinarith only [hH, hH2]
  have hHu : H < 867/1000 := by nlinarith only [hH, hH2]
  have hsl : 57/100 < s := by linarith only [hs, hHl]
  have hsu : s < 58/100 := by linarith only [hs, hHu]
  have hs2 : s^2 = 1/3 := by rw [hs]; linarith only [hH2]
  have ht : t < 87/100 := by
    have : R < 87/100 := by nlinarith only [hu]
    exact htr.trans this
  have ht0 : 0 ≤ t := by linarith only [hst, hsl]
  have hH' : Real.sqrt 3 / 2 = H := by
    apply (sq_eq_sq₀ (by positivity) hH.le).mp
    linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), hH2]
  let C := (t + 1 - s) / 2
  have hc : 1/2 ≤ C := by dsimp [C]; linarith only [hst]
  have hc' : C < 65/100 := by dsimp [C]; linarith only [ht, hsl]
  let a := Real.arccos C
  have ha : Real.cos a = C :=
    Real.cos_arccos (by linarith only [hc]) (by linarith only [hc'])
  have hsn : 0 ≤ Real.sin a := by
    rw [show a = Real.arccos C from rfl, Real.sin_arccos]
    exact Real.sqrt_nonneg _
  have hsn2 : Real.sin a ^ 2 + C^2 = 1 := by
    rw [← ha]
    exact Real.sin_sq_add_cos_sq _
  have hslo : 3/4 < Real.sin a := by nlinarith only [hsn, hsn2, hc, hc']
  have hshi : Real.sin a ≤ H := by nlinarith only [hsn, hsn2, hH, hH2, hc]
  have hct : C = (t + 1 - s) / 2 := rfl
  refine ⟨a, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have h1 : 0 ≤ (t-s)*(1-s) := mul_nonneg (sub_nonneg.mpr hst)
      (by linarith only [hsu])
    have h2 := mul_le_mul_of_nonneg_left hz ht0
    rw [ha] at h2
    dsimp [C] at h2
    linarith only [h1, h2, hs2, hR2]
  · rw [κ, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three, ha, hH']
    have hprod := mul_le_mul_of_nonneg_right hslo.le hH.le
    linarith only [hc', hprod, hHl]
  · rw [Real.cos_pi_div_six, hH', ha]
    linarith only [hc', hHl]
  · rw [ha, hct]
    linarith only [hs2, hR2, hsl]
  · rw [Real.cos_pi_div_six, Real.sin_pi_div_six, hH', ha]
    have hx : (C + H - t)^2 ≤ (1/2 + H - s)^2 := by
      apply (sq_le_sq₀ (by linarith only [hc, hHl, ht])
        (by linarith only [hHl, hsu])).mpr
      linarith only [hct, hst]
    have hy : (Real.sin a - 1/2)^2 ≤ (H - 1/2)^2 := by
      apply (sq_le_sq₀ (by linarith only [hslo]) (by linarith only [hHl])).mpr
      linarith only [hshi]
    have hHs : H*s = 1/2 := by rw [hs]; linarith only [hH2]
    linarith only [hx, hy, hH2, hHs, hs2, hR2]

private theorem endpoint_dir_add (u v : ℝ) : dir (u + v) = dir u * dir v := by
  simp only [dir, Circle.exp_add, Circle.coe_mul]

private theorem endpoint_norm {x : ℂ} {t β : ℝ} (hx : x = dir β * (-(t:ℂ)))
    (a : ℝ) : ‖x + dir (β + a)‖^2 = 1 + t^2 - 2*t*Real.cos a := by
  rw [hx, endpoint_dir_add, ← mul_add, norm_mul, show ‖dir β‖ = 1 from Circle.norm_coe _,
    one_mul, Complex.sq_norm, Complex.normSq_apply]
  simp only [dir, Circle.coe_exp, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  linarith only [Real.sin_sq_add_cos_sq a]

private theorem endpoint_norm_two {x : ℂ} {t β : ℝ} (hx : x = dir β * (-(t:ℂ)))
    (a b : ℝ) : ‖x + dir (β + a) + dir (β + b)‖^2 =
        (Real.cos a + Real.cos b - t)^2 + (Real.sin a + Real.sin b)^2 := by
  rw [hx, endpoint_dir_add, endpoint_dir_add, ← mul_add, ← mul_add, norm_mul,
    show ‖dir β‖ = 1 from Circle.norm_coe _, one_mul, Complex.sq_norm, Complex.normSq_apply]
  simp only [dir, Circle.coe_exp, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  ring

/-- Strict interior conditions at a geometric configuration. -/
theorem exists_endpoint_angles {H s R : ℝ} (h : Parameters H s R)
    {x : ℂ} (hsx : s ≤ ‖x‖) (hxr : ‖x‖ < R) :
    ∃ a b u : ℝ, Neighbor R x a ∧ Neighbor R x b ∧
      Neighbor R x u ∧ Neighbor R x (u + κ) ∧
      Visible R (x + dir a) b ∧
      Visible R (x + dir a) (u + κ) ∧ Visible R (x + dir b) u := by
  let β := (-x).arg
  have hx : x = dir β * (-(‖x‖:ℂ)) := by
    have he := Complex.norm_mul_exp_arg_mul_I (-x)
    rw [norm_neg] at he
    change (‖x‖:ℂ) * dir β = -x at he
    rw [mul_neg, mul_comm, he, neg_neg]
  obtain ⟨a, hi, ha, hf, hh, hm⟩ := endpoint_angles h hsx hxr
  have hr : 0 ≤ R := h.2.2.2.1.le
  have hv (z : ℝ) (hz : Real.cos a ≤ Real.cos z) : Visible R x (β + z) := by
    apply (sq_lt_sq₀ (norm_nonneg _) hr).mp
    rw [endpoint_norm hx]
    exact hi _ hz
  let u := β + -(Real.pi/6)
  have huv : u + κ = β + Real.pi/6 := by unfold u κ; ring
  have hu : Visible R x u := hv _ (by rw [Real.cos_neg]; exact hf)
  have hv' : Visible R x (u + κ) := by rw [huv]; exact hv _ hf
  refine ⟨β + -a, β + a, u, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hv _ (by rw [Real.cos_neg]), Or.inl ?_⟩
    rw [show β + -a + κ = β + -(a - κ) by ring]
    exact hv _ (by rw [Real.cos_neg]; exact ha)
  · refine ⟨hv _ le_rfl, Or.inr ?_⟩
    rw [add_sub_assoc]
    exact hv _ ha
  · exact ⟨hu, Or.inl hv'⟩
  · exact ⟨hv', Or.inr (by rw [add_sub_cancel_right]; exact hu)⟩
  · apply (sq_lt_sq₀ (norm_nonneg _) hr).mp
    rw [endpoint_norm_two hx, Real.cos_neg, Real.sin_neg, neg_add_cancel,
      zero_pow (by decide : 2 ≠ 0), add_zero]
    exact hh
  · rw [huv]
    apply (sq_lt_sq₀ (norm_nonneg _) hr).mp
    rw [endpoint_norm_two hx, Real.cos_neg, Real.sin_neg]
    linarith only [hm]
  · unfold u
    apply (sq_lt_sq₀ (norm_nonneg _) hr).mp
    rw [endpoint_norm_two hx, Real.cos_neg, Real.sin_neg, ← sub_eq_add_neg]
    exact hm

end Problems.DiskFive.Forest
