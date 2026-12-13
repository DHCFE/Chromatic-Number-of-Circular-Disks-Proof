import Problems.DiskFive.Transfer.Statement

/-!
An extension to the plane with sixteen additional labels.
No hypothesis is made on the radius. The labels on the open disk are
preserved pointwise, even on the exceptional set of a weak coloring.
-/
namespace Problems.DiskFive.Extension.Statement

open OAI.EuclideanFiveColor Problems.DiskFive.Transfer.Statement

def ExtendWeak : Prop :=
  ∀ (R : ℝ) (d : ℂ → Fin 4), WeakOnDisk R d →
    ∃ c : ℂ → Fin 20, Measurable c ∧ WeakColoring 20 c ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R, c z = Fin.castLE (by decide : 4 ≤ 20) (d z)

/-- The extension can moreover reserve all four original labels for the disk. -/
def ExtendReserved : Prop :=
  ∀ (R : ℝ) (d : ℂ → Fin 4), WeakOnDisk R d →
    ∃ c : ℂ → Fin 20, Measurable c ∧ WeakColoring 20 c ∧
      (∀ z ∈ Metric.ball (0 : ℂ) R, c z = Fin.castLE (by decide : 4 ≤ 20) (d z)) ∧
      (∀ z ∉ Metric.ball (0 : ℂ) R, 4 ≤ (c z).val)

end Problems.DiskFive.Extension.Statement
