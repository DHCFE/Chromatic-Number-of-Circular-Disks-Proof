import Problems.DiskFive.CompactStatement
import Mathlib.Analysis.Real.Sqrt

/-!
The exact radius problem, expressed for arbitrary centers in the lower
bound and the open disk about the origin in the upper bound.
-/
namespace Problems.DiskFive.CriticalStatement

open Problems.DiskFive.Statement Problems.DiskFive.CompactStatement

noncomputable def critical : ℝ := Real.sqrt (4/3 - 1 / Real.sqrt 3)

/-- A nonnegative closed-disk radius supporting a finite unit-distance
graph of chromatic number at least five. -/
def Achieved (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (n : ℕ) (p : Fin n → Point) (o : Point), Function.Injective p ∧
    NoFour p ∧ ∀ i, sqDist (p i) o ≤ R^2

/-- The narrow range needed for the geometric argument. -/
def SharpOpen : Prop :=
  ∀ R : ℝ, critical < R → R < 87/100 → OpenNoFour R

/-- For every strictly larger radius there is a finite witness with slack. -/
def SharpFinite : Prop :=
  ∀ R : ℝ, critical < R → FiniteInside R

/-- The achievable radii form the open ray above the threshold. -/
def SharpThreshold : Prop :=
  ∀ R : ℝ, Achieved R ↔ critical < R

/-- The infimum formulation of the exact answer. -/
def SharpInf : Prop := sInf {R : ℝ | Achieved R} = critical

end Problems.DiskFive.CriticalStatement
