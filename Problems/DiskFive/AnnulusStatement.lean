import Mathlib.Data.Real.Basic

/-!
Combinatorial obstructions on an annular mesh. Angles are measured in quarter
turns, so a full turn has length 4. Labels need not equal colors.
-/
namespace Problems.DiskFive.AnnulusStatement

/-- A triangle has at most two distinct labels. -/
def Few (a b c : ℕ) : Prop := a = b ∨ b = c ∨ a = c

/-- Rows are circles, with column N a copy of column 0. Split every rectangular
cell along the diagonal from (r,j) to (r+1,j+1). Only the displayed finite
ranges of L are used. Rows 0 and M are the inner and outer circles. -/
def Mesh (M N : ℕ) (L : ℕ → ℕ → ℕ) : Prop :=
  (∀ r, r ≤ M → L r N = L r 0) ∧
  ∀ r, r < M → ∀ j, j < N →
    Few (L r j) (L r (j+1)) (L (r+1) (j+1)) ∧
    Few (L r j) (L (r+1) (j+1)) (L (r+1) j)

/-- Sum of the directed weights on a consecutive path. -/
noncomputable def flux (w : ℕ → ℕ → ℝ) (row : ℕ → ℕ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => flux w row j + w (row j) (row (j+1))

/-- Conservation for every antisymmetric system of real transition weights. -/
def Conservation : Prop :=
  ∀ (M N : ℕ) (L : ℕ → ℕ → ℕ), Mesh M N L →
    ∀ w : ℕ → ℕ → ℝ, (∀ a b, w a b = -w b a) →
      flux w (L M) N = flux w (L 0) N

/-- If at most four labels occur on the inner row then no lift of the outer
label angles with steps strictly shorter than a quarter turn has nonzero winding.
The lift at each column must agree with its label's angle modulo full turns. -/
def ZeroWinding : Prop :=
  ∀ (M N : ℕ) (L : ℕ → ℕ → ℕ), Mesh M N L →
  ∀ inner : Fin 4 → ℕ, (∀ j, j ≤ N → ∃ i, L 0 j = inner i) →
  ∀ θ : ℕ → ℝ, (∀ a, 0 ≤ θ a ∧ θ a < 4) →
  ∀ x : ℕ → ℝ, (∀ j, j ≤ N → ∃ k : ℤ, x j = θ (L M j) + 4 * (k : ℝ)) →
    (∀ j, j < N → -1 < x (j+1) - x j ∧ x (j+1) - x j < 1) →
    x N = x 0

end Problems.DiskFive.AnnulusStatement
