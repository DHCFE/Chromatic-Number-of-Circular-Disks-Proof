import Problems.DiskFive.CriticalStatement
import Problems.DiskFive.Transfer.Statement

/-!
Measurable and almost-everywhere measurable versions. A unit edge has a
base point and a direction of length one. The angular law is normalized.
-/
namespace Problems.DiskFive.WeakStatement

open MeasureTheory OAI.EuclideanFiveColor CriticalStatement Transfer.Statement

def Bad (R : ℝ) (d : ℂ → Fin 4) : Set (ℂ × Angles) :=
  {p | p.1 ∈ Metric.ball (0:ℂ) R ∧ p.1 + direction p.2 ∈ Metric.ball (0:ℂ) R ∧
    d p.1 = d (p.1 + direction p.2)}

noncomputable def edgeMeasure : Measure (ℂ × Angles) :=
  (volume : Measure ℂ).prod angularMeasure

/-- Obstruction without the transfer theorem for arbitrary colorings. -/
def WeakNoFour : Prop :=
  ∀ R : ℝ, critical < R → ∀ d : ℂ → Fin 4, ¬ WeakOnDisk R d

/-- The measurable conclusion is unchanged by altering any null set of vertices. -/
def PositiveMass : Prop :=
  ∀ R : ℝ, critical < R → ∀ d : ℂ → Fin 4, AEMeasurable d volume →
    0 < edgeMeasure (Bad R d)

/-- Sharp weak threshold, including nonpositive radii as empty disks. -/
def WeakThreshold : Prop :=
  ∀ R : ℝ, (∃ d : ℂ → Fin 4, WeakOnDisk R d) ↔ R ≤ critical

end Problems.DiskFive.WeakStatement
