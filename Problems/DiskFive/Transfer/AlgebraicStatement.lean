import Problems.DiskFive.Transfer.Statement
import Problems.DiskFive.OAI.Analysis.PlaneSpectrum.Basic

/-!
A strengthening of DiskTransfer. The proper colouring in the hypothesis
need only exist on E, the subfield of complex numbers algebraic over ℚ.
No measurability hypothesis on this colouring is needed.
-/
namespace Problems.DiskFive.Transfer.Statement
open OAI.PlaneFiveColor.Spectral

def ProperOnAlgebraicDisk {k : ℕ} (R : ℝ) (c : E → Fin k) : Prop :=
  ∀ x y : E, x ∈ Metric.ball (0 : E) R → y ∈ Metric.ball (0 : E) R →
    ‖x - y‖ = 1 → c x ≠ c y

def AlgebraicDiskTransfer : Prop :=
  ∀ (R : ℝ), 0 < R → R < 1 → ∀ c : E → Fin 4,
    ProperOnAlgebraicDisk R c → ∃ d : ℂ → Fin 4, WeakOnDisk R d

end Problems.DiskFive.Transfer.Statement
