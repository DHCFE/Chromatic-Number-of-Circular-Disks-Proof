import Problems.DiskFive.OAI.Geometry.PlaneColoring.Coloring

/-!
Precise local transfer target. Both endpoints must be in the open disk.
The output colouring is defined on all of ℂ only to simplify measurability.
There is no claim about its values or edges outside the disk.
-/
namespace Problems.DiskFive.Transfer.Statement

open MeasureTheory OAI.EuclideanFiveColor

def ProperOnDisk {k : ℕ} (R : ℝ) (c : ℂ → Fin k) : Prop :=
  ∀ x y : ℂ, x ∈ Metric.ball (0 : ℂ) R → y ∈ Metric.ball (0 : ℂ) R →
    ‖x - y‖ = 1 → c x ≠ c y

def WeakOnDisk {k : ℕ} (R : ℝ) (d : ℂ → Fin k) : Prop :=
  Measurable d ∧ ∀ᵐ p ∂(volume : Measure ℂ).prod angularMeasure,
    p.1 ∈ Metric.ball (0 : ℂ) R →
    p.1 + direction p.2 ∈ Metric.ball (0 : ℂ) R →
    d p.1 ≠ d (p.1 + direction p.2)

def DiskTransfer : Prop :=
  ∀ (R : ℝ), 0 < R → R < 1 → ∀ c : ℂ → Fin 4,
    ProperOnDisk R c → ∃ d : ℂ → Fin 4, WeakOnDisk R d

end Problems.DiskFive.Transfer.Statement
