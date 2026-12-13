/- Adapted from openai/math, lean/OAI/Analysis/PlaneSpectrum/Representations.lean
   at 0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0, ../OAI/LICENSE).
   This module acts on the local weighted space with radius parameter R.
   All declarations in this file are in Problems.DiskFive.Transfer. -/
import Problems.DiskFive.Transfer.Space
import Problems.DiskFive.OAI.Analysis.PlaneSpectrum.Representations

namespace Problems.DiskFive.Transfer
noncomputable section
open MeasureTheory OAI OAI.PlaneFiveColor.Spectral
open OAI.EuclideanFiveColor OAI.EuclideanFiveColor.ContinuousVectors
variable (R : ℝ) (k : ℕ)
@[simp] lemma trans_apply (a : E) (ω : Space R k) (x : E) : (trans R k a ω).val x = ω.val (x+a) := rfl
@[simp] lemma rotate_apply (b : K) (ω : Space R k) (x : E) : (rotate R k b ω).val x = ω.val (kCoeff b*x) := rfl
lemma trans_continuous (a : E) : Continuous (trans R k a) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun x => (continuous_apply (x+a)).comp continuous_subtype_val
lemma rotate_continuous (b : K) : Continuous (rotate R k b) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun x => (continuous_apply (kCoeff b*x)).comp continuous_subtype_val
@[simp] lemma trans_zero (ω : Space R k) : trans R k 0 ω = ω := by apply Subtype.ext; funext x; simp
lemma trans_add (a b : E) (ω : Space R k) : trans R k a (trans R k b ω) = trans R k (a+b) ω := by apply Subtype.ext; funext x; simp [add_assoc]
@[simp] lemma rotate_one (ω : Space R k) : rotate R k 1 ω = ω := by
  apply Subtype.ext
  funext x
  have h1 : kCoeff 1 = 1 := rfl
  simp [h1]
lemma rotate_mul (a b : K) (ω : Space R k) : rotate R k a (rotate R k b ω) = rotate R k (a*b) ω := by
  apply Subtype.ext
  funext x
  change ω.val (kCoeff b * (kCoeff a * x)) = ω.val (kCoeff (a*b)*x)
  have he : kCoeff (a*b) = kCoeff a * kCoeff b := by rfl
  rw [he]; ring_nf
lemma covariance (a : E) (b : K) (ω : Space R k) : trans R k a (rotate R k b ω) = rotate R k b (trans R k (kCoeff b*a) ω) := by
  apply Subtype.ext
  funext x
  simp only [trans_apply,rotate_apply,mul_add]
def transHomeo (a : E) : Space R k ≃ₜ Space R k where
  toFun := trans R k a
  invFun := trans R k (-a)
  left_inv ω := by rw [trans_add,neg_add_cancel,trans_zero]
  right_inv ω := by rw [trans_add,add_neg_cancel,trans_zero]
  continuous_toFun := trans_continuous R k a
  continuous_invFun := trans_continuous R k (-a)
def rotateHomeo (b : K) : Space R k ≃ₜ Space R k where
  toFun := rotate R k b
  invFun := rotate R k b⁻¹
  left_inv ω := by rw [rotate_mul,inv_mul_cancel,rotate_one]
  right_inv ω := by rw [rotate_mul,mul_inv_cancel,rotate_one]
  continuous_toFun := rotate_continuous R k b
  continuous_invFun := rotate_continuous R k b⁻¹
abbrev Trans := Additive DiscreteE
def tr (a : Trans) : Space R k → Space R k := trans R k (Multiplicative.toAdd (Additive.toMul a))
def ro (b : Rot) : Space R k → Space R k := rotate R k (rotMul b)
def measure (ω : Space R k) : Measure (Space R k) := EuclideanFiveColor.StationaryMean.measure (tr R k) (ro R k) ω
instance (ω : Space R k) : IsProbabilityMeasure (measure R k ω) := inferInstanceAs (IsProbabilityMeasure (EuclideanFiveColor.StationaryMean.measure (tr R k) (ro R k) ω))
lemma trans_preserving (ω : Space R k) (a : E) : MeasurePreserving (trans R k a) (measure R k ω) (measure R k ω) := by
  apply EuclideanFiveColor.StationaryMean.preserving_of_average (tr R k) (ro R k) ω (transHomeo R k a)
  intro f
  apply EuclideanFiveColor.StationaryMean.average_translation (tr R k) (ro R k) ω
    (fun a b x => trans_add R k _ _ x) (fun b a => Additive.ofMul (Multiplicative.ofAdd (kCoeff (rotMul b)*Multiplicative.toAdd (Additive.toMul a))))
    (fun a b x => covariance R k _ _ x) (Additive.ofMul (Multiplicative.ofAdd a)) f (trans_continuous R k a)
lemma rotate_preserving (ω : Space R k) (b : K) : MeasurePreserving (rotate R k b) (measure R k ω) (measure R k ω) := by
  apply EuclideanFiveColor.StationaryMean.preserving_of_average (tr R k) (ro R k) ω (rotateHomeo R k b)
  intro f
  exact EuclideanFiveColor.StationaryMean.average_rotation (tr R k) (ro R k) ω
    (fun a b x => rotate_mul R k _ _ x) (mulRot b) f (rotate_continuous R k b)

variable (ω : Space R k)
abbrev Hilbert := Lp ℂ 2 (measure R k ω)
def translation (a : E) : unitary (Hilbert R k ω →L[ℂ] Hilbert R k ω) :=
  Koopman.unitary (measure R k ω) (transHomeo R k a).toMeasurableEquiv (trans_preserving R k ω a)
def rotation (b : K) : unitary (Hilbert R k ω →L[ℂ] Hilbert R k ω) :=
  Koopman.unitary (measure R k ω) (rotateHomeo R k b).toMeasurableEquiv (rotate_preserving R k ω b)
lemma translation_apply (a : E) (v : Hilbert R k ω) :
    (translation R k ω a : Hilbert R k ω →L[ℂ] Hilbert R k ω) v =
      Lp.compMeasurePreserving (trans R k a) (trans_preserving R k ω a) v := rfl
lemma rotation_apply (b : K) (v : Hilbert R k ω) :
    (rotation R k ω b : Hilbert R k ω →L[ℂ] Hilbert R k ω) v =
      Lp.compMeasurePreserving (rotate R k b) (rotate_preserving R k ω b) v := rfl
def representation : DiscreteE →* unitary (Hilbert R k ω →L[ℂ] Hilbert R k ω) where
  toFun a := translation R k ω (Multiplicative.toAdd a)
  map_one' := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    change Lp.compMeasurePreserving (trans R k 0) (trans_preserving R k ω 0) v = v
    have he : trans R k 0 = id := funext (trans_zero R k)
    simp only [he,Lp.compMeasurePreserving_id_apply]
  map_mul' a b := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    change Lp.compMeasurePreserving (trans R k (Multiplicative.toAdd a+Multiplicative.toAdd b)) _ v =
      Lp.compMeasurePreserving (trans R k (Multiplicative.toAdd a)) _ (Lp.compMeasurePreserving (trans R k (Multiplicative.toAdd b)) _ v)
    rw [← Lp.compMeasurePreserving_comp_apply]
    congr 2
    funext x
    exact (congrArg (fun c => trans R k c x) (add_comm _ _)).trans (trans_add R k _ _ x).symm
lemma op_apply (a : E) (v : Hilbert R k ω) : op (representation R k ω) a v =
    Lp.compMeasurePreserving (trans R k a) (trans_preserving R k ω a) v := rfl
lemma rotation_covariance (b : K) (a : E) (v : Hilbert R k ω) :
    (rotation R k ω b : Hilbert R k ω →L[ℂ] Hilbert R k ω) (op (representation R k ω) a v) =
      op (representation R k ω) (kCoeff b*a) ((rotation R k ω b : Hilbert R k ω →L[ℂ] Hilbert R k ω) v) := by
  simp only [rotation_apply,op_apply,← Lp.compMeasurePreserving_comp_apply]
  congr 2
  funext x
  exact covariance R k a b x

end
end Problems.DiskFive.Transfer
