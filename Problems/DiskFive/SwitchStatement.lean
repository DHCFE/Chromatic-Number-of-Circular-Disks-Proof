import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
Essential switches for a binary state function on a visible interval.
Here the measure on the real angle coordinate is Lebesgue volume.
-/
namespace Problems.DiskFive.SwitchStatement

open Set MeasureTheory

/-- Every open neighborhood contains a positive-measure piece of each state. -/
def Essential (state : ℝ → Bool) (x : ℝ) : Prop :=
  ∀ b : Bool, ∀ U : Set ℝ, IsOpen U → x ∈ U →
    0 < volume {t | t ∈ U ∧ state t = b}

/-- A shift by κ interchanging the two states almost everywhere in the
overlap forces two essential switches there and in its translate. -/
def PairedSwitch : Prop :=
  ∀ (γ κ : ℝ), 0 < κ → κ < γ →
  ∀ state : ℝ → Bool,
    (∀ᵐ t : ℝ ∂volume, t ∈ Ioo (-γ) (γ - κ) → state t ≠ state (t + κ)) →
    ∃ t ∈ Ioo (-γ) (γ - κ), t + κ ∈ Ioo (-γ) γ ∧ Essential state t ∧ Essential state (t + κ)

end Problems.DiskFive.SwitchStatement
