import Problems.DiskFive.Forest.VariationBound
import Problems.DiskFive.OAI.Geometry.PlaneColoring.Rigidity

/-!
Subdivide one displacement into many equal small steps. A change of group
requires a change at some step, and the cost of the union is bounded by
the number of steps times the cost of a single step on a larger ball.
-/

noncomputable section
namespace Problems.DiskFive.Forest

open Set Filter Topology MeasureTheory
open OAI.EuclideanFiveColor (local_ae_translation_constant)

private theorem changes_steps (c : ℂ → Bool) (y : ℂ) (R : ℝ) (w : ℂ)
    (n : ℕ) (hn : (n : ℝ) * ‖w‖ < R/2) :
    volume (changes c y (R/2) (n • w)) ≤ (n : ENNReal) * volume (changes c y R w) := by
  induction n with
  | zero => simp [changes]
  | succ n ih =>
    have hs : (n : ℝ) * ‖w‖ < R/2 := by
      push_cast at hn
      linarith only [hn, norm_nonneg w]
    have hsub : changes c y (R/2) ((n+1) • w) ⊆
        changes c y (R/2) (n • w) ∪ ((fun z : ℂ => z + n • w) ⁻¹' changes c y R w) := by
      rintro q ⟨hq, hne⟩
      by_cases he : c (q + n • w) = c q
      · right
        refine ⟨?_, fun hqw => hne ?_⟩
        · have ht := dist_triangle (q + n • w) q y
          rw [dist_eq_norm (q + n • w) q, add_sub_cancel_left] at ht
          apply Metric.mem_ball.mpr
          exact ht.trans_lt (by linarith only [Metric.mem_ball.mp hq,
            (norm_nsmul_le (n := n) (a := w)).trans_lt hs])
        · rw [succ_nsmul, ← add_assoc]
          exact hqw.trans he
      · exact Or.inl ⟨hq, he⟩
    apply (measure_mono hsub).trans
    apply (measure_union_le _ _).trans
    rw [measure_preimage_add_right, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left (ih hs) _

private theorem variation_zero {c : ℂ → Bool} {y : ℂ} {R C : ℝ}
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      volume (changes c y R w) ≤ ENNReal.ofReal (C * (ε * ‖w‖)))
    (v : ℂ) (hv : ‖v‖ < R/2) : volume (changes c y (R/2) v) = 0 := by
  by_cases hv0 : v = 0
  · simp [changes, hv0]
  have ht : Tendsto (fun ε : ℝ => ENNReal.ofReal (C * (ε * ‖v‖)))
      (𝓝[>] 0) (𝓝 0) := by
    have ht' : Tendsto (fun ε : ℝ => C * (ε * ‖v‖))
        (𝓝[>] 0) (𝓝 (C * (0 * ‖v‖))) :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const ‖v‖).const_mul C
    simpa using ENNReal.tendsto_ofReal ht'
  apply le_antisymm _ bot_le
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhdsWithin_iff.mp (hb ε hε)
  obtain ⟨n, hn⟩ := exists_nat_gt (‖v‖ / δ)
  have hn0 : 0 < (n : ℝ) := (div_nonneg (norm_nonneg _) hδ.le).trans_lt hn
  let w : ℂ := (n : ℝ)⁻¹ • v
  have hnv : n • w = v := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_inv_smul₀ hn0.ne' _
  have hnorm : (n : ℝ) * ‖w‖ = ‖v‖ := by
    calc
      _ = ‖(n : ℝ) • w‖ := by rw [norm_smul (n : ℝ) w, Real.norm_of_nonneg hn0.le]
      _ = ‖v‖ := by rw [Nat.cast_smul_eq_nsmul, hnv]
  have hwδ : ‖w‖ < δ := by
    apply lt_of_mul_lt_mul_left _ hn0.le
    rw [hnorm]
    exact (div_lt_iff₀ hδ).mp hn
  have hw0 : w ≠ 0 := fun e => hv0 (by rw [← hnv, e, smul_zero])
  have hbw : volume (changes c y R w) ≤ ENNReal.ofReal (C * (ε * ‖w‖)) :=
    hsmall ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hwδ, hw0⟩
  calc
    _ = volume (changes c y (R/2) (n • w)) := by rw [hnv]
    _ ≤ (n : ENNReal) * volume (changes c y R w) :=
      changes_steps c y R w n (hnorm.trans_lt hv)
    _ ≤ (n : ENNReal) * ENNReal.ofReal (C * (ε * ‖w‖)) := mul_le_mul_right hbw _
    _ = _ := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn0.le]
      congr 1
      rw [← hnorm]
      ring

theorem variation : Variation := by
  intro d hd y X Y s h
  obtain ⟨R, hR, C, hb⟩ := variation_bound s h
  have hshift (v : ℂ) (hv : ‖v‖ < R/2) : ∀ᵐ q : ℂ ∂volume, q ∈ Metric.ball y (R/2) →
      groupSide d X (q+v) = groupSide d X q := by
    apply ae_iff.mpr
    simpa only [Classical.not_imp, changes, ne_eq] using variation_zero hb v hv
  have hm : Measurable (groupSide d X) :=
    (measurable_of_finite (fun i : Fin 4 => decide (i ∈ X))).comp hd
  obtain ⟨r, hr, _, b, he⟩ :=
    local_ae_translation_constant _ hm (half_pos hR) (half_pos hR) hshift
  refine ⟨r, hr, ?_⟩
  cases b with
  | false =>
    right
    filter_upwards [he] with q hq hqr
    exact (s.2.2.2 _).resolve_left (decide_eq_false_iff_not.mp (hq hqr))
  | true =>
    left
    filter_upwards [he] with q hq hqr
    exact decide_eq_true_iff.mp (hq hqr)

end Problems.DiskFive.Forest
