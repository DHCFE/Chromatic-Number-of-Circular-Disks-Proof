import Problems.DiskFive.Statement

/-!
A geometric and a graph-theoretic specification for the semicircle search.
An index predicate selects any subset of the supplied vertices.
-/
namespace Problems.DiskFive.WindowStatement

open Problems.DiskFive.Statement

noncomputable def det (p q : Point) : ℝ :=
  p.1 * q.2 - p.2 * q.1

def Boundary {n : ℕ} (p : Fin n → Point) (i : Fin n) : Prop :=
  sqDist (p i) (0, 0) = 1

/-- The diameter line is open at the antipodal end and closed at the anchor.
All nonboundary points are retained. -/
def Window {n : ℕ} (p : Fin n → Point) (a i : Fin n) : Prop :=
  Boundary p i → 0 < det (p a) (p i) ∨
    (det (p a) (p i) = 0 ∧ 0 < dot (p a) (p i))

def FitsOn {n : ℕ} (p : Fin n → Point) (K : Fin n → Prop) : Prop :=
  ∃ (c : Point) (r : ℝ), 0 ≤ r ∧ r < 1 ∧ ∀ i, K i → sqDist (p i) c ≤ r^2

/-- Colors on omitted vertices are arbitrary and play no part in the test. -/
def NoFourOn {n : ℕ} (p : Fin n → Point) (K : Fin n → Prop) : Prop :=
  ∀ color : Fin n → Fin 4, ∃ i j : Fin n, K i ∧ K j ∧
    sqDist (p i) (p j) = 1 ∧ color i = color j

/-- Any subset that fits is contained in a window. With no boundary points a
single test on all vertices suffices. -/
def WindowCriterion : Prop :=
  ∀ (n : ℕ) (p : Fin n → Point), (∀ i, sqDist (p i) (0, 0) ≤ 1) →
    ∀ K : Fin n → Prop, FitsOn p K ↔
      (¬ ∃ a, Boundary p a) ∨ (∃ a, Boundary p a ∧ ∀ i, K i → Window p a i)

/-- An exact reduction for vertex deletion, with no restriction on the number
of deleted vertices. This does not quantify over new embeddings. -/
def SearchCriterion : Prop :=
  ∀ (n : ℕ) (p : Fin n → Point), (∀ i, sqDist (p i) (0, 0) ≤ 1) →
    ((∃ K : Fin n → Prop, FitsOn p K ∧ NoFourOn p K) ↔
      ((¬ ∃ a, Boundary p a) ∧ NoFour p) ∨
      (∃ a, Boundary p a ∧ NoFourOn p (Window p a)))

end Problems.DiskFive.WindowStatement
