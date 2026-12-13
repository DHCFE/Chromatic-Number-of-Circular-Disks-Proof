import Problems.DiskFive.Statement

/-!
The radius squared in the 2021 Polymath four-color construction is
4/3 - 1/√3. The parameter s is its positive offset 1/√3.
A closed-disk coloring is stronger than the finite-set assertion.
-/

namespace Problems.DiskFive.Lower.Statement

open Problems.DiskFive.Statement

/-- Every closed disk of squared radius 4/3 − 1/√3 admits a single proper
four-coloring, including all boundary points. The total coloring function
may be assigned arbitrary values outside the indicated disk. -/
def CriticalClosed : Prop :=
  ∀ s : ℝ, 0 < s → s^2 = 1/3 →
    ∀ o : Point, ∃ color : Point → Fin 4, ∀ p q : Point,
      sqDist p o ≤ 4/3 - s → sqDist q o ≤ 4/3 - s →
      sqDist p q = 1 → color p ≠ color q

/-- Finite-set consequence in the notation of the original disk problem.
No injectivity or nonemptiness is required. -/
def FiniteLower : Prop :=
  ∀ s : ℝ, 0 < s → s^2 = 1/3 →
    ∀ (n : ℕ) (p : Fin n → Point) (o : Point),
      (∀ i, sqDist (p i) o ≤ 4/3 - s) → ¬ NoFour p

end Problems.DiskFive.Lower.Statement
