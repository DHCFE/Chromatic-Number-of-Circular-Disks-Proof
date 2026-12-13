import Problems.DiskFive.Forest.Statement
import Problems.DiskFive.OAI.Geometry.PlaneColoring.Transitions

/-!
A two-class partition of the palette with no cross transition edge is
essentially constant near the center. No unit-distance assumption enters.
-/

namespace Problems.DiskFive.Forest

open MeasureTheory
open Problems.DiskFive.PaletteStatement
open OAI.EuclideanFiveColor (TransitionEdge)

def Variation : Prop :=
  ∀ (d : ℂ → Fin 4), Measurable d → ∀ (y : ℂ) (X Y : Palette), Split X Y →
  (∀ i ∈ X, ∀ j ∈ Y, ¬TransitionEdge d i j y) →
  ∃ r : ℝ, 0 < r ∧
    ((∀ᵐ z : ℂ ∂volume, z ∈ Metric.ball y r → d z ∈ X) ∨
     (∀ᵐ z : ℂ ∂volume, z ∈ Metric.ball y r → d z ∈ Y))

end Problems.DiskFive.Forest
