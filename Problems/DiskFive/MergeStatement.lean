import Problems.DiskFive.Statement
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
A continuum lemma for merging labels that meet the inner boundary of the
annulus. We use the ordinary product topology on ℝ × ℝ. Length comparisons
are made with Euclidean squared distances, not the product metric.
-/
namespace Problems.DiskFive.MergeStatement

open Problems.DiskFive.Statement

/-- Rows of the cross-distance matrix do not straddle 1. -/
def OneSide (K L : Set Point) : Prop :=
  ∀ x ∈ K, ∀ y ∈ L, ∀ z ∈ L, sqDist x y < 1 → sqDist x z ≤ 1

/-- Two distinct centers have at most two common unit neighbors. -/
def NoK23 : Prop :=
  ∀ a b u v w : Point, a ≠ b → u ≠ v → u ≠ w →
    sqDist a u = 1 → sqDist b u = 1 → sqDist a v = 1 →
    sqDist b v = 1 → sqDist a w = 1 → sqDist b w = 1 → v = w

/-- If neither rows nor columns straddle 1 and there is a strictly short
cross-pair, then all cross-pairs have distance at most 1. -/
def MergeBound : Prop :=
  ∀ K L : Set Point, IsPreconnected K → IsPreconnected L →
    OneSide K L → OneSide L K → (∃ a ∈ K, ∃ u ∈ L, sqDist a u < 1) →
    ∀ b ∈ K, ∀ v ∈ L, sqDist b v ≤ 1

end Problems.DiskFive.MergeStatement
