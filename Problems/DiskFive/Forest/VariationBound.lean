import Problems.DiskFive.Forest.VariationStatement

/-!
The amount of movement between two groups of colors is sublinear if
every cross pair is missing. The ratio argument uses the same definition
as OpenAI's PlaneColoring/Accumulation.lean, missing_edge_lim, with
the estimate kept in ENNReal throughout.
-/
noncomputable section
namespace Problems.DiskFive.Forest

open Set Filter Topology MeasureTheory
open Problems.DiskFive.PaletteStatement
open OAI.EuclideanFiveColor (TransitionEdge transitionRatio transitionSet)

def groupSide (d : ℂ → Fin 4) (X : Palette) (q : ℂ) : Bool :=
  decide (d q ∈ X)

def changes (c : ℂ → Bool) (y : ℂ) (R : ℝ) (h : ℂ) : Set ℂ :=
  {q | q ∈ Metric.ball y R ∧ c (q + h) ≠ c q}

private theorem variation_pair {d : ℂ → Fin 4} {y : ℂ} {i j : Fin 4} (hne : i ≠ j)
    (h : ¬TransitionEdge d i j y) :
    ∃ R : ℝ, 0 < R ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      volume (transitionSet d i j y R w) ≤ ENNReal.ofReal (ε * ‖w‖) := by
  have hn : ¬∀ R : ℝ, 0 < R →
      0 < limsup (transitionRatio d i j y R) (𝓝[≠] (0 : ℂ)) := fun h' => h ⟨hne, h'⟩
  push Not at hn
  obtain ⟨R, hR, hlim⟩ := hn
  have ht : Tendsto (transitionRatio d i j y R) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le bot_le hlim
  refine ⟨R, hR, fun ε hε => ?_⟩
  have hw : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hw, ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))]
    with w hw' hsmall
  rw [ENNReal.ofReal_mul hε.le]
  exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hw')).ne'
    ENNReal.ofReal_ne_top).mp (le_of_lt hsmall)

theorem variation_bound {d : ℂ → Fin 4} {y : ℂ} {X Y : Palette} (s : Split X Y)
    (h : ∀ i ∈ X, ∀ j ∈ Y, ¬TransitionEdge d i j y) :
    ∃ R : ℝ, 0 < R ∧ ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      volume (changes (groupSide d X) y R w) ≤ ENNReal.ofReal (C * (ε * ‖w‖)) := by
  let I := {i : Fin 4 // i ∈ X} × {j : Fin 4 // j ∈ Y}
  obtain ⟨i₀, hi₀⟩ := s.1
  obtain ⟨j₀, hj₀⟩ := s.2.1
  let : Nonempty I := ⟨⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩⟩
  have each (p : I) : ∃ R : ℝ, 0 < R ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      volume (transitionSet d p.1.val p.2.val y R w) ≤ ENNReal.ofReal (ε * ‖w‖) := by
    have hne : p.1.val ≠ p.2.val := fun he =>
      Finset.disjoint_left.mp s.2.2.1 p.1.property (he.symm ▸ p.2.property)
    exact variation_pair hne (h _ p.1.property _ p.2.property)
  choose R hR hr using each
  obtain ⟨p₀, _, hmin⟩ := Finset.exists_min_image Finset.univ R Finset.univ_nonempty
  refine ⟨R p₀, hR p₀, Fintype.card I, fun ε hε => ?_⟩
  have hall : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ p : I,
      volume (transitionSet d p.1.val p.2.val y (R p) w) ≤ ENNReal.ofReal (ε * ‖w‖) :=
    Filter.eventually_all.mpr fun p => hr p ε hε
  filter_upwards [hall] with w hw
  let T (p : I) := transitionSet d p.1.val p.2.val y (R p) w
  have hsub : changes (groupSide d X) y (R p₀) w ⊆ ⋃ p : I, T p := by
    rintro q ⟨hq, hdiff⟩
    have hb (p : I) : q ∈ Metric.ball y (R p) :=
      Metric.ball_subset_ball (hmin p (Finset.mem_univ _)) hq
    apply Set.mem_iUnion.mpr
    by_cases hqX : d q ∈ X
    · have hwX : d (q+w) ∉ X := fun hwX => hdiff (by simp [groupSide, hqX, hwX])
      have hwY := (s.2.2.2 _).resolve_left hwX
      exact ⟨⟨⟨d q, hqX⟩, ⟨d (q+w), hwY⟩⟩, hb _, Or.inl ⟨rfl, rfl⟩⟩
    · have hwX : d (q+w) ∈ X := by
        by_contra hn
        exact hdiff (by simp [groupSide, hqX, hn])
      have hqY := (s.2.2.2 _).resolve_left hqX
      exact ⟨⟨⟨d (q+w), hwX⟩, ⟨d q, hqY⟩⟩, hb _, Or.inr ⟨rfl, rfl⟩⟩
  calc
    _ ≤ volume (⋃ p : I, T p) := measure_mono hsub
    _ ≤ ∑ p : I, volume (T p) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _p : I, ENNReal.ofReal (ε * ‖w‖) := Finset.sum_le_sum fun p _ => hw p
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end Problems.DiskFive.Forest
