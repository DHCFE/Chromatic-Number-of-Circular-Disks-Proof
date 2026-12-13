import Problems.DiskFive.CoverStatement
import Mathlib.Topology.MetricSpace.Closeds

/-!
A sequence of open covers relative to a compact annulus. Multiplicity is at
most two. Two convergent sequences of continua of one colour, selected at
the same scales, have one-sided distance limits. They need not belong to
the same connected component.
-/
open Set Filter Topology TopologicalSpace
open Problems.DiskFive.CoverStatement

namespace Problems.DiskFive.Topology

def Traces (U : ℕ → Fin 4 → Set ℂ) (i : Fin 4) (φ : ℕ → ℕ)
    (K : ℕ → NonemptyCompacts ℂ) : Prop :=
  ∀ n, IsPreconnected (K n : Set ℂ) ∧ (K n : Set ℂ) ⊆ annulus ∩ closure (U (φ n) i)

def LimitCovers : Prop :=
  ∃ U : ℕ → Fin 4 → Set ℂ,
    (∀ n, LocallyCovered (U n)) ∧
    (∀ n, OrderTwo (U n)) ∧
    (∀ n i z, z ∈ annulus → z ∈ U n i → U n i ∈ 𝓝[annulus] z) ∧
    ∀ i (φ : ℕ → ℕ), StrictMono φ →
      ∀ K L : ℕ → NonemptyCompacts ℂ, Traces U i φ K → Traces U i φ L →
      ∀ A B : NonemptyCompacts ℂ, Tendsto K atTop (𝓝 A) → Tendsto L atTop (𝓝 B) →
      OneSide (A : Set ℂ) (B : Set ℂ)

end Problems.DiskFive.Topology
