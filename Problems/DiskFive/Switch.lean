import Problems.DiskFive.SwitchStatement
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
A switch is obtained directly from connectedness. The points where false
is locally null and the points where true is locally null form disjoint
open sets. A shift-conjugate pair of intervals cannot both lie in one of
these sets. This argument needs no measurability of the binary function.
-/
namespace Problems.DiskFive.Switch

open Set MeasureTheory SwitchStatement

private def missing (state : ℝ → Bool) (b : Bool) : Set ℝ :=
  {x | ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ volume {t | t ∈ U ∧ state t = b} = 0}

private theorem missing_open (state : ℝ → Bool) (b : Bool) : IsOpen (missing state b) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨U, hu, hx, hz⟩ := hx
  exact ⟨U, fun _ hy => ⟨U, hu, hy, hz⟩, hu, hx⟩

private theorem missing_disjoint (state : ℝ → Bool) :
    Disjoint (missing state false) (missing state true) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨U, hu, hx, hz⟩ := hx
  obtain ⟨V, hv, hy, hw⟩ := hy
  have hp : 0 < volume (U ∩ V) := (hu.inter hv).measure_pos volume ⟨x, hx, hy⟩
  apply hp.ne'
  apply measure_mono_null _ (measure_union_null hz hw)
  intro t ht
  cases hf : state t
  · exact Or.inl ⟨ht.1, hf⟩
  · exact Or.inr ⟨ht.2, hf⟩

private theorem flip : ∀ a b : Bool, (!a) ≠ b → b = a := by decide

/-- Only null sets in the actual overlap are transported. -/
private theorem shift {γ κ : ℝ} {state : ℝ → Bool}
    (h : ∀ᵐ t : ℝ ∂volume, t ∈ Ioo (-γ) (γ - κ) → state t ≠ state (t + κ))
    {x : ℝ} (hx : x ∈ Ioo (-γ) (γ - κ)) {b : Bool} (hm : x + κ ∈ missing state b) :
    x ∈ missing state (!b) := by
  obtain ⟨U, hu, hxu, hz⟩ := hm
  let V := (fun t : ℝ => t + κ) ⁻¹' U
  have hv : IsOpen V := hu.preimage (continuous_id.add continuous_const)
  refine ⟨Ioo (-γ) (γ - κ) ∩ V, isOpen_Ioo.inter hv, ⟨hx, hxu⟩, ?_⟩
  have hz' : volume ((fun t : ℝ => t + κ) ⁻¹' {t | t ∈ U ∧ state t = b}) = 0 := by
    rw [measure_preimage_add_right, hz]
  apply measure_mono_null _ (measure_union_null hz' (ae_iff.mp h))
  intro t ht
  obtain ⟨⟨ht1, ht2⟩, ht3⟩ := ht
  by_cases he : state t = state (t + κ)
  · exact Or.inr (fun hh => hh ht1 he)
  · rw [ht3] at he
    exact Or.inl ⟨ht2, flip _ _ he⟩

private theorem essential_of_not_missing {state : ℝ → Bool} {x : ℝ}
    (h : ∀ b, x ∉ missing state b) : Essential state x := by
  intro b U hu hx
  exact pos_iff_ne_zero.mpr (fun hz => h b ⟨U, hu, hx, hz⟩)

theorem PairedSwitch : SwitchStatement.PairedSwitch := by
  intro γ κ hk hg state h
  let J := Ioo (-γ) (γ - κ)
  have hd := missing_disjoint state
  have h1 : -κ ∈ J := ⟨by linarith only [hg], by linarith only [hk, hg]⟩
  have h2 : -κ + κ ∈ J := ⟨by linarith only [hk, hg], by linarith only [hg]⟩
  have hn : ¬J ⊆ missing state false ∪ missing state true := by
    intro hs
    have hj : IsPreconnected J := isPreconnected_Ioo
    rcases hj.subset_or_subset (missing_open state false) (missing_open state true) hd hs
      with hf | ht
    · exact Set.disjoint_left.mp hd (hf h1) (shift h h1 (hf h2))
    · exact Set.disjoint_left.mp hd (shift h h1 (ht h2)) (ht h1)
  obtain ⟨x, hx, nx⟩ := Set.not_subset.mp hn
  have hm : ∀ b, x ∉ missing state b := by
    intro b hb
    cases b
    · exact nx (Or.inl hb)
    · exact nx (Or.inr hb)
  have hs : x + κ ∈ Ioo (-γ) γ :=
    ⟨by linarith only [hx.1, hk], by linarith only [hx.2]⟩
  exact ⟨x, hx, hs, essential_of_not_missing hm,
    essential_of_not_missing (fun b hb => hm (!b) (shift h hx hb))⟩

end Problems.DiskFive.Switch
