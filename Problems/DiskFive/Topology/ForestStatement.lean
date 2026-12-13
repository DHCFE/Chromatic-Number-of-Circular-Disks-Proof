import Problems.DiskFive.Topology.Statement
import Problems.DiskFive.OAI.Geometry.PlaneColoring.Transitions

/-!
The four-colour annulus version of the forest approximation. The
transition edge is exactly the one from the plane-colouring library.
The translated unit-distance restriction holds locally, for each fixed
direction up to a possibly direction-dependent null set.
-/
open Set Filter Topology TopologicalSpace MeasureTheory
open Problems.DiskFive.CoverStatement
open OAI.EuclideanFiveColor

namespace Problems.DiskFive.Topology

/- Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1,
   lean/OAI/Geometry/PlaneColoring/Accumulation.lean (Apache-2.0).
   This is the four-colour specialization, included here to keep the
   statement independent of the later interface theorems. -/
private lemma four_symm (c : ℂ → Fin 4) {i j : Fin 4} {x : ℂ} (h : TransitionEdge c i j x) :
    TransitionEdge c j i x := by
  have he : transitionRatio c j i x=transitionRatio c i j x := by
    funext R z
    have hs : transitionSet c j i x R z=transitionSet c i j x R z := by
      ext q
      simp only [transitionSet,Set.mem_ofPred_eq,or_comm]
    change volume _ / _ = volume _ / _
    rw [hs]
  exact ⟨h.1.symm,by simpa only [he] using h.2⟩

def transitionGraph (c : ℂ → Fin 4) (x : ℂ) : SimpleGraph (Fin 4) where
  Adj i j := TransitionEdge c i j x
  symm := ⟨fun _ _ h => four_symm c h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def LocalUnit (c : ℂ → Fin 4) (R : ℝ) : Prop :=
  ∀ u : ℂ, ‖u‖ = 1 → ∀ᵐ z ∂(volume : Measure ℂ),
    z ∈ Metric.ball (0:ℂ) R → z + u ∈ Metric.ball (0:ℂ) R → c z ≠ c (z + u)

def ForestApproximation : Prop :=
  ∀ (c : ℂ → Fin 4), Measurable c → ∀ R : ℝ, 3/4 < R → LocalUnit c R →
    (∀ x ∈ annulus, (transitionGraph c x).IsAcyclic) → LimitCovers

end Problems.DiskFive.Topology
