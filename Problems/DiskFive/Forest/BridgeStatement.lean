import Problems.DiskFive.Forest.Statement
import Problems.DiskFive.Topology.ForestStatement
import Problems.DiskFive.Transfer.Statement

/-!
The connection between a weak coloring of one disk and the angular laws.
The extra labels are only for using the all-plane sampling lemmas.
-/
namespace Problems.DiskFive.Forest

open MeasureTheory OAI.EuclideanFiveColor

noncomputable def diskGraph (R : ℝ) (d : ℂ → Fin 4) (x : ℂ) : SimpleGraph (Fin 4) :=
  if ‖x‖ < R then Topology.transitionGraph d x else ⊥

def SamplingBridge : Prop :=
  ∀ (R : ℝ) (d : ℂ → Fin 4), Transfer.Statement.WeakOnDisk R d →
    (∃ c : ℂ → Fin 20, Measurable c ∧ WeakColoring 20 c ∧
      ∀ z ∈ Metric.ball (0:ℂ) R, c z = Fin.castLE (by decide : 4 ≤ 20) (d z)) →
    Topology.LocalUnit d R ∧ ∃ P : Pal, Laws R P (diskGraph R d)

end Problems.DiskFive.Forest
