import Problems.DiskFive.Topology.Statement

/-!
Consequences of a one-sided distance obstruction on Hausdorff limits of
monochromatic continua. This module fixes the interface to the cover argument.
-/
open Set Filter Topology TopologicalSpace
open Problems.DiskFive.CoverStatement

namespace Problems.DiskFive.LimitStatement

/-- At one scale, pairs of nonempty continua with a short cross-pair
have all cross-distances bounded by d. The two continua may coincide. -/
def Bound (V : Set ℂ) (d : ℝ) : Prop :=
  ∀ K L : NonemptyCompacts ℂ,
    IsPreconnected (K : Set ℂ) → (K : Set ℂ) ⊆ annulus ∩ closure V →
    IsPreconnected (L : Set ℂ) → (L : Set ℂ) ⊆ annulus ∩ closure V →
    (∃ a ∈ (K : Set ℂ), ∃ b ∈ (L : Set ℂ), dist a b ≤ 49/50) →
    ∀ x ∈ (K : Set ℂ), ∀ y ∈ (L : Set ℂ), dist x y ≤ d

/-- The one-sided limit hypothesis forces a uniform bound at all sufficiently
large scales. No regularity of the individual sets is needed here. -/
def HausdorffBound : Prop :=
  ∀ (U : ℕ → Fin 4 → Set ℂ) (i : Fin 4),
    (∀ (φ : ℕ → ℕ), StrictMono φ →
      ∀ K L : ℕ → NonemptyCompacts ℂ, Topology.Traces U i φ K → Topology.Traces U i φ L →
      ∀ A B : NonemptyCompacts ℂ, Tendsto K atTop (𝓝 A) → Tendsto L atTop (𝓝 B) →
      OneSide (A : Set ℂ) (B : Set ℂ)) →
    ∀ d : ℝ, 1 < d → ∀ᶠ n in atTop, Bound (U n i) d

/-- Merge the components meeting the inner circle within each color. -/
def MergedObstruction : Prop :=
  ∀ U : Fin 4 → Set ℂ, LocallyCovered U → OrderTwo U →
    (∀ i z, z ∈ annulus → z ∈ U i → U i ∈ 𝓝[annulus] z) →
    (∀ i, Bound (U i) (21/20)) → False

/-- The complete topological conclusion after smoothing. -/
def NoLimitCovers : Prop := ¬ Topology.LimitCovers

end Problems.DiskFive.LimitStatement
