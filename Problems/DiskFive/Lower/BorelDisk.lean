import Problems.DiskFive.Lower.BorelCore
import Problems.DiskFive.Critical

/-! The Reuleaux coloring and its Borel boundary convention. -/
namespace Problems.DiskFive.Lower.BorelCore

open Problems.DiskFive.Statement Problems.DiskFive.CriticalStatement

theorem near_set (q : Point) : MeasurableSet {p | sqDist p q < 1} := by
  have hd : Continuous (fun p => sqDist p q) := by unfold sqDist; fun_prop
  exact (isOpen_lt hd continuous_const).measurableSet

theorem far_set (q : Point) : MeasurableSet {p | 1 < sqDist p q} := by
  have hd : Continuous (fun p => sqDist p q) := by unfold sqDist; fun_prop
  exact (isOpen_lt continuous_const hd).measurableSet

theorem closed_disk (t : ℝ) : MeasurableSet {p : Point | p.1^2+p.2^2 ≤ t} := by
  have hr : Continuous (fun p : Point => p.1^2 + p.2^2) := by fun_prop
  exact (isClosed_le hr continuous_const).measurableSet

theorem measured_central (h : ℝ) : MeasurableSet {p | central h p} :=
  (near_set (A h)).inter ((near_set (B h)).inter (near_set (C h)))

theorem measured_wide (h : ℝ) : MeasurableSet {p | wide h p} :=
  (far_set (A h)).inter ((near_set (B h)).inter (near_set (C h)))

theorem measured_cycle (h : ℝ) : Measurable (cycle h) := by
  have hc : Continuous (cycle h) := by unfold cycle; fun_prop
  exact hc.measurable

theorem measured_wing (h : ℝ) : MeasurableSet {p | wing h p} :=
  (measured_wide h).union ((closed_disk (4/3 - 2*h)).inter
    ((near_set (A h)).inter ((far_set (B h)).inter (far_set (C h)))))

theorem measured_region (h : ℝ) (k : Fin 4) : MeasurableSet {p | Region h k p} := by
  by_cases h0 : k = 0
  · simp only [Region, if_pos h0]
    exact measured_central h
  by_cases h1 : k = 1
  · simp only [Region, if_neg h0, if_pos h1]
    exact measured_wing h
  by_cases h2 : k = 2
  · simp only [Region, if_neg h0, if_neg h1, if_pos h2]
    exact (measured_wing h).preimage (measured_cycle h)
  simp only [Region, if_neg h0, if_neg h1, if_neg h2]
  exact (measured_wing h).preimage ((measured_cycle h).comp (measured_cycle h))

private theorem region_proper {h : ℝ} (H : Param h) (k : Fin 4) (p q : Point)
    (hp : Region h k p) (hq : Region h k q) : sqDist p q ≠ 1 := by
  by_cases h0 : k = 0
  · simp only [Region, if_pos h0] at hp hq
    exact (central_dist H hp hq).ne
  by_cases h1 : k = 1
  · simp only [Region, if_neg h0, if_pos h1] at hp hq
    exact wing_dist H hp hq
  by_cases h2 : k = 2
  · simp only [Region, if_neg h0, if_neg h1, if_pos h2] at hp hq
    rw [← cycle_dist H]
    exact wing_dist H hp hq
  simp only [Region, if_neg h0, if_neg h1, if_neg h2] at hp hq
  rw [← cycle_dist H, ← cycle_dist H]
  exact wing_dist H hp hq

theorem disk (o : ℂ) : ∃ d : ℂ → Fin 4, Measurable d ∧
    ∀ x y : ℂ, ‖x-o‖ ≤ critical → ‖y-o‖ ≤ critical → ‖x-y‖ = 1 → d x ≠ d y := by
  let h : ℝ := (1 / Real.sqrt 3) / 2
  have H : Param h := by
    have hp : 0 < 1 / Real.sqrt 3 := one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    have he : (1 / Real.sqrt 3)^2 = 1/3 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    unfold h
    exact ⟨by linarith only [hp], by linarith only [he]⟩
  have hi (p : Point) (hp : p.1^2 + p.2^2 ≤ critical^2) : inside h p := by
    rw [Critical.critical_data.2.2] at hp
    unfold inside h
    linarith only [hp]
  exact lift critical (inside h) hi (color (inside h) (Region h) (measured_region h)
    (fun _ hp => stable_region H hp) (region_proper H)) o

end Problems.DiskFive.Lower.BorelCore
