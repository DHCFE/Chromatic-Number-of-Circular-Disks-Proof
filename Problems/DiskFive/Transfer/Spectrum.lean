/- Adapted from openai/math, lean/OAI/Geometry/PlaneColoring/BorelTransfer.lean
   at 0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0, ../OAI/LICENSE).
   Here each colour has a real weight in [0,1]. The total will be shown to
   survive projection separately. The only spectral vanishing hypothesis below
   is supplied by OAI.PlaneFiveColor.Spectral.residual_fourier in Solution.lean. -/
import Problems.DiskFive.Transfer.Action
import Problems.DiskFive.OAI.Geometry.PlaneColoring.BorelTransfer

namespace Problems.DiskFive.Transfer

noncomputable section
open MeasureTheory Filter Topology OAI OAI.PlaneFiveColor.Spectral
open OAI.EuclideanFiveColor OAI.EuclideanFiveColor.ContinuousVectors
open scoped InnerProductSpace
variable (R : ℝ) (k : ℕ) (ω : Space R k)

def colorValue (i : Fin k) (η : Space R k) : ℂ := ((η.val 0 i : ℝ) : ℂ)

lemma color_memLp (i : Fin k) : MemLp (colorValue R k i) 2 (measure R k ω) := by
  refine MemLp.of_bound ?_ 1 ?_
  · have hc : Continuous (colorValue R k i) :=
      Complex.continuous_ofReal.comp <| continuous_subtype_val.comp <|
        (continuous_apply i).comp ((continuous_apply (0 : E)).comp continuous_subtype_val)
    exact hc.aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro η
    simp only [colorValue, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (η.val 0 i).property.1]
    exact (η.val 0 i).property.2
abbrev colorVector (i : Fin k) : Hilbert R k ω := (color_memLp R k ω i).toLp (colorValue R k i)
lemma color_ae (i : Fin k) : colorVector R k ω i =ᵐ[measure R k ω] colorValue R k i := (color_memLp R k ω i).coeFn_toLp
lemma color_rotation_fixed (i : Fin k) (b : K) :
    (rotation R k ω b : Hilbert R k ω →L[ℂ] Hilbert R k ω) (colorVector R k ω i) = colorVector R k ω i := by
  rw [rotation_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (colorVector R k ω i) (rotate_preserving R k ω b),
    (rotate_preserving R k ω b).quasiMeasurePreserving.ae (color_ae R k ω i),color_ae R k ω i] with η h1 h2 h3
  simp only [Function.comp_apply,h1,h2,h3,colorValue,rotate_apply,mul_zero]
lemma color_unit_correlation (i : Fin k) (b : K) :
    ⟪colorVector R k ω i,op (representation R k ω) (kCoeff b) (colorVector R k ω i)⟫_ℂ = 0 := by
  rw [op_apply,L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [color_ae R k ω i,Lp.coeFn_compMeasurePreserving (colorVector R k ω i) (trans_preserving R k ω (kCoeff b)),
    (trans_preserving R k ω (kCoeff b)).quasiMeasurePreserving.ae (color_ae R k ω i)] with η h1 h2 h3
  simp only [h1,h2,Function.comp_apply,h3,colorValue,trans_apply,zero_add]
  have hp := η.property.1 0 (kCoeff b) (by
    change ‖(0 : ℂ) - (b.val : ℂ)‖ = 1
    rw [zero_sub, norm_neg]
    exact Circle.norm_coe b.val) i
  rcases mul_eq_zero.mp hp with hi | hi <;> simp [hi]

instance continuous_complete : CompleteSpace (space (A := E) (representation R k ω)) :=
  (isClosed_space (A := E) (representation R k ω)).completeSpace_coe
def projected (i : Fin k) : Hilbert R k ω := (space (A := E) (representation R k ω)).starProjection (colorVector R k ω i)
lemma projected_range (i : Fin k) : ∀ᵐ η ∂measure R k ω,
    ((projected R k ω i) η).im = 0 ∧ 0 ≤ ((projected R k ω i) η).re ∧ ((projected R k ω i) η).re ≤ 1 := by
  apply projection_range (measure R k ω) (representation R k ω) (trans R k) (trans_preserving R k ω) (op_apply R k ω)
  filter_upwards [color_ae R k ω i] with η h
  rw [h]
  exact ⟨rfl, (η.val 0 i).property.1, (η.val 0 i).property.2⟩

lemma projected_rotation_fixed (i : Fin k) (b : K) :
    (rotation R k ω b : Hilbert R k ω →L[ℂ] Hilbert R k ω) (projected R k ω i) = projected R k ω i := by
  exact projection_covariance_fixed (representation R k ω) (rotation R k ω b)
    (Homeomorph.mulLeft₀ (kCoeff b) (kCoeff_ne_zero b)) (mul_zero _)
    (rotation_covariance R k ω b) _ (color_rotation_fixed R k ω i b)

/-- Spectral input restricted to this concrete probability space. -/
def ResidualVanishing : Prop :=
  ∀ v : Hilbert R k ω, v ∈ (space (A := E) (representation R k ω))ᗮ →
    (∀ b : K, (rotation R k ω b : Hilbert R k ω →L[ℂ] Hilbert R k ω) v = v) →
    ∀ z : E, z ≠ 0 → ⟪v, op (representation R k ω) z v⟫_ℂ = 0

lemma projected_unit_correlation (hr : ResidualVanishing R k ω) (i : Fin k) (b : K) :
    ⟪projected R k ω i,op (representation R k ω) (kCoeff b) (projected R k ω i)⟫_ℂ = 0 := by
  have hb := hr
    (colorVector R k ω i-projected R k ω i)
    ((space (A := E) (representation R k ω)).sub_starProjection_mem_orthogonal (colorVector R k ω i))
    (fun b => by rw [map_sub,color_rotation_fixed,projected_rotation_fixed]) (kCoeff b) (kCoeff_ne_zero b)
  exact (projection_coefficient (representation R k ω) (colorVector R k ω i) (kCoeff b) hb).trans (color_unit_correlation R k ω i b)

lemma projected_continuous (i : Fin k) : projected R k ω i ∈ space (A := E) (representation R k ω) :=
  (space (A := E) (representation R k ω)).starProjection_apply_mem _
def fieldVector (i : Fin k) (x : ℂ) : Hilbert R k ω := orbitExtension (representation R k ω) (projected R k ω i) x
lemma fieldVector_continuous (i : Fin k) : Continuous (fieldVector R k ω i) :=
  orbitExtension_continuous _ (projected_continuous R k ω i)
lemma fieldVector_algebraic (i : Fin k) (a : E) : fieldVector R k ω i (a : ℂ) = op (representation R k ω) a (projected R k ω i) :=
  orbitExtension_eq _ (projected_continuous R k ω i) a

lemma fieldVector_range (i : Fin k) (x : ℂ) : ∀ᵐ η ∂measure R k ω,
    (fieldVector R k ω i x η).im = 0 ∧ 0 ≤ (fieldVector R k ω i x η).re ∧ (fieldVector R k ω i x η).re ≤ 1 := by
  have he : clamp_lipschitz.compLp clamp_zero (fieldVector R k ω i x) = fieldVector R k ω i x := by
    refine dense_E.denseRange_val.induction_on x (isClosed_eq
      ((clamp_lipschitz.continuous_compLp clamp_zero).comp (fieldVector_continuous R k ω i)) (fieldVector_continuous R k ω i)) ?_
    intro a
    rw [fieldVector_algebraic,op_apply]
    apply Lp.ext
    filter_upwards [clamp_lipschitz.coeFn_compLp clamp_zero (Lp.compMeasurePreserving (trans R k a) (trans_preserving R k ω a) (projected R k ω i)),
      Lp.coeFn_compMeasurePreserving (projected R k ω i) (trans_preserving R k ω a),
      (trans_preserving R k ω a).quasiMeasurePreserving.ae (projected_range R k ω i)] with η h1 h2 h3
    simp only [Function.comp_apply] at h1 h2
    rw [h1,h2]
    exact clamp_eq h3
  have ha := clamp_lipschitz.coeFn_compLp clamp_zero (fieldVector R k ω i x)
  rw [he] at ha
  filter_upwards [ha] with η hη
  exact hη.symm ▸ clamp_range _
lemma fieldVector_unit_correlation (hr : ResidualVanishing R k ω) (i : Fin k) (x : ℂ) (u : Circle) :
    ⟪fieldVector R k ω i x,fieldVector R k ω i (x+u)⟫_ℂ = 0 := by
  rw [show ⟪fieldVector R k ω i x,fieldVector R k ω i (x+u)⟫_ℂ =
    ⟪projected R k ω i,fieldVector R k ω i u⟫_ℂ from
    orbitExtension_inner _ (projected_continuous R k ω i) (projected_continuous R k ω i) x u]
  apply circle_closed_induction (isClosed_eq (continuous_const.inner (fieldVector_continuous R k ω i)) continuous_const) _ u
  intro b
  change ⟪projected R k ω i,fieldVector R k ω i ((kCoeff b : E) : ℂ)⟫_ℂ = 0
  rw [fieldVector_algebraic]
  exact projected_unit_correlation R k ω hr i b
end
end Problems.DiskFive.Transfer
