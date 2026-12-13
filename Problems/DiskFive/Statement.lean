import Mathlib.Data.Real.Basic

/-!
The finite unit-distance problem in a disk of radius strictly less than one.
We work in Cartesian coordinates and compare squared distances throughout.
-/
namespace Problems.DiskFive.Statement

abbrev Point := ℝ × ℝ

noncomputable def sqDist (p q : Point) : ℝ :=
  (p.1 - q.1)^2 + (p.2 - q.2)^2

noncomputable def dot (p q : Point) : ℝ :=
  p.1 * q.1 + p.2 * q.2

/-- One closed disk of nonnegative radius strictly below one covers all the points. -/
def Fits {n : ℕ} (p : Fin n → Point) : Prop :=
  ∃ (c : Point) (r : ℝ), 0 ≤ r ∧ r < 1 ∧ ∀ i, sqDist (p i) c ≤ r^2

/-- Every assignment of four colors has a monochromatic unit-distance pair. -/
def NoFour {n : ℕ} (p : Fin n → Point) : Prop :=
  ∀ color : Fin n → Fin 4, ∃ i j : Fin n,
    sqDist (p i) (p j) = 1 ∧ color i = color j

/-- The main open question. The vertex set is finite, with no coincident points. -/
def Main : Prop :=
  ∃ (n : ℕ) (p : Fin n → Point), Function.Injective p ∧ Fits p ∧ NoFour p

/-- The boundary points all lie in the same open semicircle.
The condition also holds when there are no boundary points. -/
def OpenSemicircle {n : ℕ} (p : Fin n → Point) : Prop :=
  ∃ u : Point, u ≠ (0, 0) ∧ ∀ i, sqDist (p i) (0, 0) = 1 → 0 < dot (p i) u

/-- The criterion permits repeated input points and the empty input. -/
def Semicircle : Prop :=
  ∀ (n : ℕ) (p : Fin n → Point), (∀ i, sqDist (p i) (0, 0) ≤ 1) →
    (Fits p ↔ OpenSemicircle p)

end Problems.DiskFive.Statement
