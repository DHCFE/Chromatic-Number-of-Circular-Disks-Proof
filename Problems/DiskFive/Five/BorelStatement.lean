import Problems.DiskFive.Transfer.Statement

/-! Borel proper and weak five-colorings of all disks through radius one. -/
namespace Problems.DiskFive.Five.BorelStatement

open Problems.DiskFive.Transfer.Statement

def UnitBorel : Prop :=
  ∀ o : ℂ, ∃ d : ℂ → Fin 5, Measurable d ∧
    ∀ x y : ℂ, ‖x-o‖ ≤ 1 → ‖y-o‖ ≤ 1 → ‖x-y‖ = 1 → d x ≠ d y

def WeakThroughOne : Prop :=
  ∀ R : ℝ, R ≤ 1 → ∃ d : ℂ → Fin 5, WeakOnDisk R d

end Problems.DiskFive.Five.BorelStatement
