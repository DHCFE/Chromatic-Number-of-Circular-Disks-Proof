import Problems.DiskFive.AnnulusStatement
import Problems.DiskFive.Statement
import Mathlib.Data.Finset.Basic

/-!
A finite obstruction to four colors for a positive-width forbidden band.
The symmetric function D will be squared Euclidean distance. No triangle
inequality or regularity of the coloring is built into the combinatorial core.
-/
namespace Problems.DiskFive.BandStatement

open Problems.DiskFive.AnnulusStatement Problems.DiskFive.Statement

/-- Two equal labels on 4n columns must be at most n−2 cyclic steps apart. -/
def Clustered (n : ℕ) (row : ℕ → ℕ) : Prop :=
  ∀ i j, i ≤ j → j ≤ 4*n → row i = row j →
    j + 2 ≤ i + n ∨ i + 3*n + 2 ≤ j

def OuterObstruction : Prop :=
  ∀ (M n : ℕ) (L : ℕ → ℕ → ℕ), 2 ≤ n → Mesh M (4*n) L →
    (∃ inner : Fin 4 → ℕ, ∀ j, j ≤ 4*n → ∃ i, L 0 j = inner i) →
    Clustered n (L M) → False

variable {V : Type}

/-- A closed forbidden interval around 1, in the values of D. -/
def Ban (D : V → V → ℝ) (τ : ℝ) (x y : V) : Prop :=
  1 - τ ≤ D x y ∧ D x y ≤ 1 + τ

/-- Adjacent grid vertices are close enough to preserve the near/far
classification with respect to any third vertex of the same color. -/
def Step (S : V → Prop) (D : V → V → ℝ) (τ : ℝ) (x y : V) : Prop :=
  ∀ z, S z → D x z < D y z + τ ∧ D y z < D x z + τ

/-- A mesh face with two common neighbors joined by a forbidden edge. -/
def Face (S : V → Prop) (D : V → V → ℝ) (τ : ℝ) (x y z : V) : Prop :=
  Step S D τ x y ∧ Step S D τ y z ∧ Step S D τ x z ∧
  ∃ u v, S u ∧ S v ∧ Ban D τ u v ∧
    Ban D τ x u ∧ Ban D τ x v ∧ Ban D τ y u ∧
    Ban D τ y v ∧ Ban D τ z u ∧ Ban D τ z v

/-- The finite list of conditions on one annular grid and its auxiliary points. -/
def BandGrid (S : V → Prop) (D : V → V → ℝ) (τ : ℝ) (M n : ℕ) (X : ℕ → ℕ → V) : Prop :=
  (∀ r, r ≤ M → ∀ j, j ≤ 4*n → S (X r j)) ∧
  (∀ r, r ≤ M → X r (4*n) = X r 0) ∧
  (∀ i j, i ≤ 4*n → j ≤ 4*n → D (X 0 i) (X 0 j) ≤ 1) ∧
  (∀ i j, i ≤ j → j ≤ 4*n → i + n ≤ j + 1 → j ≤ i + 3*n + 1 →
    1 - τ ≤ D (X M i) (X M j)) ∧
  (∀ r, r < M → ∀ j, j < 4*n →
    Face S D τ (X r j) (X r (j+1)) (X (r+1) (j+1)) ∧
    Face S D τ (X r j) (X (r+1) (j+1)) (X (r+1) j))

def BandObstruction : Prop :=
  ∀ (V : Type) (S : V → Prop) (D : V → V → ℝ),
  (∀ x, D x x = 0) → (∀ x y, D x y = D y x) →
  ∀ (τ : ℝ) (M n : ℕ) (X : ℕ → ℕ → V), 0 < τ → τ < 1 → 2 ≤ n →
  BandGrid S D τ M n X →
  ∀ c : V → Fin 4, ∃ x y, S x ∧ S y ∧ Ban D τ x y ∧ c x = c y

/-- A genuine finite Euclidean witness for every positive tolerance in squared
distance, on the closed annulus with radii 1/2 and 1/√2. The graph has no loops. -/
def FiniteBand : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ S : Finset Point,
    (∀ p ∈ S, 1/4 ≤ sqDist p (0, 0) ∧ sqDist p (0, 0) ≤ 1/2) ∧
    ∀ c : Point → Fin 4, ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ Ban sqDist ε p q ∧ c p = c q

end Problems.DiskFive.BandStatement
