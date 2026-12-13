import Problems.DiskFive.Transfer.Spectrum

/-!
The local step. The total weight has a continuous translation orbit and
therefore survives projection. At any spatial location x, an a.e. limit of
a subsequence along algebraic points bounds the sum from below. The region
used in Sample.lean is defined by a countable family of open conditions.
-/
namespace Problems.DiskFive.Transfer

noncomputable section
open MeasureTheory Filter Topology OAI.PlaneFiveColor.Spectral
open OAI.EuclideanFiveColor OAI.EuclideanFiveColor.ContinuousVectors
open scoped InnerProductSpace
variable (R : ℝ) (k : ℕ) (ω : Space R k)

def sumVector : Hilbert R k ω := ∑ i : Fin k, colorVector R k ω i

lemma sumVector_ae : sumVector R k ω =ᵐ[measure R k ω]
    fun η => ((total (η.val 0) : ℝ) : ℂ) := by
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (colorVector R k ω),
    ae_all_iff.mpr (color_ae R k ω)] with η h1 h2
  unfold sumVector
  rw [h1]
  simp only [h2, colorValue, total, Complex.ofReal_sum]

lemma translated_sum_ae (a : E) :
    op (representation R k ω) a (sumVector R k ω) =ᵐ[measure R k ω]
      fun η => ((total (η.val a) : ℝ) : ℂ) := by
  rw [op_apply]
  filter_upwards [Lp.coeFn_compMeasurePreserving (sumVector R k ω) (trans_preserving R k ω a),
    (trans_preserving R k ω a).quasiMeasurePreserving.ae (sumVector_ae R k ω)]
    with η he ht
  simp only [he, Function.comp_apply, ht, trans_apply, zero_add]

lemma sumVector_continuous : sumVector R k ω ∈ space (A := E) (representation R k ω) := by
  apply (mem_space _ _).mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : E) hε] with a ha
  have hbound : ∀ᵐ η ∂measure R k ω,
      ‖(op (representation R k ω) a (sumVector R k ω) - sumVector R k ω) η‖ ≤
        dist (a : ℂ) 0 := by
    filter_upwards [translated_sum_ae R k ω a, sumVector_ae R k ω,
      Lp.coeFn_sub (op (representation R k ω) a (sumVector R k ω)) (sumVector R k ω)]
      with η ht hs hsub
    rw [hsub, Pi.sub_apply, ht, hs, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h₁ : total (η.val a) ≤ total (η.val 0) + dist (a : ℂ) 0 := η.property.2.1 a 0
    have h₂ : total (η.val 0) ≤ total (η.val a) + dist (0 : ℂ) a := η.property.2.1 0 a
    rw [dist_comm] at h₂
    exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (show dist (a : ℂ) 0 < ε from ha)
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound dist_nonneg hbound

lemma projected_sum : ∑ i : Fin k, projected R k ω i = sumVector R k ω := by
  unfold projected
  rw [← map_sum]
  exact (space (A := E) (representation R k ω)).starProjection_eq_self_iff.mpr
    (sumVector_continuous R k ω)

def fieldSum (x : ℂ) : Hilbert R k ω := ∑ i : Fin k, fieldVector R k ω i x

lemma fieldSum_continuous : Continuous (fieldSum R k ω) :=
  continuous_finsetSum _ fun i _ => fieldVector_continuous R k ω i

lemma fieldSum_algebraic (a : E) : fieldSum R k ω a =ᵐ[measure R k ω]
    fun η => ((total (η.val a) : ℝ) : ℂ) := by
  unfold fieldSum
  simp only [fieldVector_algebraic, ← map_sum, projected_sum]
  exact translated_sum_ae R k ω a

lemma fieldSum_positive (x : ℂ) : ∀ᵐ η ∂measure R k ω,
    (x,η) ∈ region R k → 0 < (fieldSum R k ω x η).re := by
  obtain ⟨s, hs, ht⟩ := mem_closure_iff_seq_limit.mp (dense_E x)
  have hc := (fieldSum_continuous R k ω).continuousAt.tendsto.comp ht
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hc).exists_seq_tendsto_ae
  have hval (n : ℕ) := fieldSum_algebraic R k ω (⟨s n, hs n⟩ : E)
  filter_upwards [hae, ae_all_iff.mpr hval] with η hη hv
  rintro ⟨a, ha⟩
  have ht' : Tendsto (fun i => (fieldSum R k ω (s (ns i)) η).re)
      atTop (𝓝 (fieldSum R k ω x η).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hη
  have hd : Tendsto (fun i => dist (s (ns i)) (a : ℂ)) atTop (𝓝 (dist x (a : ℂ))) :=
    (ht.comp hns.tendsto_atTop).dist tendsto_const_nhds
  have hle : total (η.val a) ≤ (fieldSum R k ω x η).re + dist x (a : ℂ) := by
    apply ge_of_tendsto (ht'.add hd)
    apply Filter.Eventually.of_forall
    intro i
    have hvi : fieldSum R k ω (s (ns i)) η =
        ((total (η.val ⟨s (ns i), hs (ns i)⟩) : ℝ) : ℂ) := hv (ns i)
    rw [hvi, Complex.ofReal_re, dist_comm]
    exact η.property.2.1 a ⟨s (ns i), hs (ns i)⟩
  change dist x (a : ℂ) < total (η.val a) at ha
  linarith only [ha, hle]

end
end Problems.DiskFive.Transfer
