import Problems.DiskFive.Lower.BorelDisk
import Problems.DiskFive.Five.Solution

/-! The fifth color uses the same finite Borel selection as the first four. -/
namespace Problems.DiskFive.Five.BorelDisk

open Problems.DiskFive.Statement Problems.DiskFive.Lower Problems.DiskFive.Lower.BorelCore

private theorem measured_tip (h : ℝ) : MeasurableSet {p | tip h p} :=
  (closed_disk 1).inter
    ((near_set (A h)).inter ((far_set (B h)).inter (far_set (C h))))

private theorem measured_main (h : ℝ) : MeasurableSet {p | mainPatch h p} :=
  (measured_wide h).union ((measured_tip h).inter
    ((isClosed_le continuous_snd continuous_const).measurableSet))

private theorem measured_extra (h : ℝ) : MeasurableSet {p | extra h p} :=
  (measured_tip h).inter ((isClosed_le continuous_const continuous_snd).measurableSet)

private theorem measured_fifth (h : ℝ) : MeasurableSet {p | fifth h p} :=
  (measured_extra h).union (((measured_extra h).preimage (measured_cycle h)).union
    ((measured_extra h).preimage ((measured_cycle h).comp (measured_cycle h))))

private theorem measured (h : ℝ) (k : Fin 5) : MeasurableSet {p | region h k p} := by
  by_cases h0 : k = 0
  · simp only [region, if_pos h0]
    exact measured_central h
  by_cases h1 : k = 1
  · simp only [region, if_neg h0, if_pos h1]
    exact measured_main h
  by_cases h2 : k = 2
  · simp only [region, if_neg h0, if_neg h1, if_pos h2]
    exact (measured_main h).preimage (measured_cycle h)
  by_cases h3 : k = 3
  · simp only [region, if_neg h0, if_neg h1, if_neg h2, if_pos h3]
    exact (measured_main h).preimage ((measured_cycle h).comp (measured_cycle h))
  simp only [region, if_neg h0, if_neg h1, if_neg h2, if_neg h3]
  exact measured_fifth h

theorem disk (o : ℂ) : ∃ d : ℂ → Fin 5, Measurable d ∧
    ∀ x y : ℂ, ‖x-o‖ ≤ 1 → ‖y-o‖ ≤ 1 → ‖x-y‖ = 1 → d x ≠ d y := by
  let h : ℝ := Real.sqrt (1/12)
  have hp : (0:ℝ) < 1/12 := by linarith
  have H : Param h := ⟨Real.sqrt_pos.mpr hp, Real.sq_sqrt hp.le⟩
  have hi (p : Point) (hd : p.1^2 + p.2^2 ≤ (1:ℝ)^2) : unitDisk p := by
    simpa [unitDisk] using hd
  exact BorelCore.lift 1 unitDisk hi (BorelCore.color unitDisk (region h) (measured h)
    (fun _ hd => Five.stable_region H hd) (fun _ _ _ => region_dist H)) o

end Problems.DiskFive.Five.BorelDisk
