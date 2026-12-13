import Problems.DiskFive.WeakStatement

/-!
Give a marked edge its new parameters after a translation and rotation.
Haar invariance of angles and translation invariance of area imply that
this reparametrization preserves area times normalized angular measure.
-/
namespace Problems.DiskFive.EdgeMotion

open MeasureTheory Filter OAI.EuclideanFiveColor WeakStatement

noncomputable def place (z : ℂ) (t : Angles) (p : ℂ × Angles) : ℂ × Angles :=
  (p.1 + direction p.2 * z, p.2 + t)

theorem preserving (z : ℂ) (t : Angles) :
    MeasurePreserving (place z t) edgeMeasure edgeMeasure := by
  have h : MeasurePreserving
      (fun p : Angles × ℂ => (p.1 + t, p.2 + direction p.1 * z))
      (angularMeasure.prod (volume : Measure ℂ)) (angularMeasure.prod (volume : Measure ℂ)) :=
    (measurePreserving_add_right angularMeasure t).skew_product
      (g := fun s x => x + direction s * z)
      (measurable_snd.add ((direction_continuous.measurable.comp measurable_fst).mul
        measurable_const))
      (Eventually.of_forall fun s =>
        (measurePreserving_add_right (volume : Measure ℂ) (direction s * z)).map_eq)
  exact Measure.measurePreserving_swap.comp (h.comp Measure.measurePreserving_swap)

end Problems.DiskFive.EdgeMotion
