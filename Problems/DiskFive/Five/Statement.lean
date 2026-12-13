import Problems.DiskFive.Statement

/-!
A five-coloring of the closed unit disk, including every boundary point.
It restricts to any finite point set covered by a disk of radius at most one.
-/
namespace Problems.DiskFive.Five.Statement

open Problems.DiskFive.Statement

def UnitClosed : Prop :=
  ∀ o : Point, ∃ color : Point → Fin 5, ∀ p q : Point,
    sqDist p o ≤ 1 → sqDist q o ≤ 1 →
    sqDist p q = 1 → color p ≠ color q

def FiniteUpper : Prop :=
  ∀ (n : ℕ) (p : Fin n → Point), Fits p →
    ∃ color : Fin n → Fin 5, ∀ i j, sqDist (p i) (p j) = 1 → color i ≠ color j

end Problems.DiskFive.Five.Statement
