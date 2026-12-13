import Mathlib.Analysis.Complex.Basic

/-!
The annulus and cover obstruction used in the sharp threshold argument.
Only neighborhoods relative to the annulus matter. The index set may be
infinite. No regularity of the individual sets outside the annulus is needed.
-/
namespace Problems.DiskFive.CoverStatement

open Set Topology

def annulus : Set ℂ := {z | 49/100 ≤ ‖z‖ ∧ ‖z‖ ≤ 3/4}

variable {ι : Type} (U : ι → Set ℂ)

/-- At each point one label contains a whole relative neighborhood. -/
def LocallyCovered : Prop := ∀ z ∈ annulus, ∃ i, U i ∈ 𝓝[annulus] z

def OrderTwo : Prop :=
  ∀ z ∈ annulus, ∀ i j k, z ∈ U i → z ∈ U j → z ∈ U k → i = j ∨ j = k ∨ i = k

def InnerFour : Prop :=
  ∃ inner : Fin 4 → ι, ∀ z : ℂ, ‖z‖ = 49/100 → ∀ i, z ∈ U i → ∃ a, i = inner a

def ShortLabels : Prop :=
  ∀ i, ∀ x ∈ annulus, x ∈ U i → ∀ y ∈ annulus, y ∈ U i → (dist x y)^2 < 9/8

def CoverObstruction : Prop :=
  ∀ (I : Type) (V : I → Set ℂ), LocallyCovered V → OrderTwo V → InnerFour V →
    ShortLabels V → False

def Cover21 : Prop :=
  ∀ (I : Type) (V : I → Set ℂ), LocallyCovered V → OrderTwo V → InnerFour V →
    (∀ i, ∀ x ∈ annulus, x ∈ V i → ∀ y ∈ annulus, y ∈ V i → dist x y ≤ 21/20) → False

/-- The continuum merge lemma in the same complex coordinates. -/
def OneSide (K L : Set ℂ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ L, ∀ z ∈ L, dist x y < 1 → dist x z ≤ 1

def ComplexMerge : Prop :=
  ∀ K L : Set ℂ, IsPreconnected K → IsPreconnected L →
    OneSide K L → OneSide L K → (∃ a ∈ K, ∃ u ∈ L, dist a u < 1) →
    ∀ b ∈ K, ∀ v ∈ L, dist b v ≤ 1

end Problems.DiskFive.CoverStatement
