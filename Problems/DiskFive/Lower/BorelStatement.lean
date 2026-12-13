import Problems.DiskFive.CriticalStatement
import Problems.DiskFive.Transfer.Statement

/-!
A Borel proper coloring of the entire closed critical disk, with no
exceptional points, and the resulting weak coloring of any smaller ball.
-/
namespace Problems.DiskFive.Lower.BorelStatement

open Problems.DiskFive.CriticalStatement Problems.DiskFive.Transfer.Statement

def ClosedBorel : Prop :=
  ∀ o : ℂ, ∃ d : ℂ → Fin 4, Measurable d ∧
    ∀ x y : ℂ, ‖x-o‖ ≤ critical → ‖y-o‖ ≤ critical → ‖x-y‖ = 1 → d x ≠ d y

def WeakSubcritical : Prop :=
  ∀ R : ℝ, R ≤ critical → ∃ d : ℂ → Fin 4, WeakOnDisk R d

end Problems.DiskFive.Lower.BorelStatement
