import Problems.DiskFive.Statement

/-!
A color function on the whole plane can be restricted to any open disk.
Conversely an assignment on the disk extends arbitrarily outside it.
No regularity or definability of the assignment is required.
-/
namespace Problems.DiskFive.CompactStatement

open Problems.DiskFive.Statement

def OpenNoFour (R : ℝ) : Prop :=
  ∀ color : Point → Fin 4, ∃ a b : Point, sqDist a (0, 0) < R^2 ∧
    sqDist b (0, 0) < R^2 ∧ sqDist a b = 1 ∧ color a = color b

def FiniteInside (R : ℝ) : Prop :=
  ∃ (n : ℕ) (p : Fin n → Point), Function.Injective p ∧ NoFour p ∧
    ∃ r : ℝ, 0 ≤ r ∧ r < R ∧ ∀ i, sqDist (p i) (0, 0) ≤ r^2

def OpenCompactness : Prop :=
  ∀ R : ℝ, 0 < R → (OpenNoFour R ↔ FiniteInside R)

/-- A conditional implication, with the uncolorability of the open disk
remaining a separate hypothesis. -/
def MainBridge : Prop :=
  ∀ R : ℝ, 0 < R → R ≤ 1 → OpenNoFour R → Main

end Problems.DiskFive.CompactStatement
