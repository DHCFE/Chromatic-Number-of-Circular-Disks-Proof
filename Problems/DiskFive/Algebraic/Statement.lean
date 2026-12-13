import Problems.DiskFive.CriticalStatement
import Mathlib.RingTheory.Algebraic.Defs

/-!
The unit-distance graph includes every unit pair, even after deleting
vertices. A deleted vertex has a dummy colour which is never tested.
The containing disk has rational radius and is centred at the origin.
-/
namespace Problems.DiskFive.Algebraic.Statement
open Problems.DiskFive.Statement Problems.DiskFive.CriticalStatement

def Coordinates {n : ℕ} (p : Fin n → Point) : Prop :=
  ∀ i, IsAlgebraic ℚ (p i).1 ∧ IsAlgebraic ℚ (p i).2

def HasFive {n : ℕ} (p : Fin n → Point) : Prop :=
  ∃ c : Fin n → Fin 5, ∀ i j, sqDist (p i) (p j) = 1 → c i ≠ c j

def DeleteFour {n : ℕ} (p : Fin n → Point) : Prop :=
  ∀ a, ∃ c : Fin n → Fin 4, ∀ i j, i ≠ a → j ≠ a →
    sqDist (p i) (p j) = 1 → c i ≠ c j

def ExactInside (R : ℝ) : Prop :=
  ∃ (n : ℕ) (p : Fin n → Point), Function.Injective p ∧ Coordinates p ∧
    NoFour p ∧ HasFive p ∧ DeleteFour p ∧
    ∃ r : ℚ, 0 < r ∧ (r : ℝ) < R ∧ r < 1 ∧ ∀ i, sqDist (p i) (0, 0) ≤ (r : ℝ)^2

def SharpAlgebraic : Prop := ∀ R : ℝ, critical < R → ExactInside R

end Problems.DiskFive.Algebraic.Statement
