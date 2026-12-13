import Problems.DiskFive.Forest.ForestFinite
import Problems.DiskFive.Switch

/-!
Two almost-everywhere arguments used to exclude four-cycles. No
measurability of the varying center is needed. The angle coordinate is
translated only after the center is fixed.
-/

noncomputable section
namespace Problems.DiskFive.Forest.Step

open Set MeasureTheory PaletteStatement SharpGeometryStatement SwitchStatement

lemma translated {f : ℝ → Prop} (h : ∀ᵐ u : ℝ, f u) (a : ℝ) :
    ∀ᵐ u : ℝ, f (u + a) := by
  apply ae_iff.mpr
  change volume ((fun u => u + a) ⁻¹' {u | ¬ f u}) = 0
  rw [measure_preimage_add_right, ae_iff.mp h]

private lemma next_takes_both {R : ℝ} {P : Pal} {G : Graph} (h : Laws R P G)
    {x : ℂ} {t : ℝ} {X Y : Palette} (hs : Split X Y)
    (hX : Occurs P x t X) (hY : Occurs P x t Y) :
    ∀ᵐ u : ℝ, Visible R (x + dir t) u → TakesBoth X Y (P (x + dir t) u) := by
  filter_upwards [h.follower x t X hX, h.follower x t Y hY] with u hu hv hvis
  obtain ⟨i,hi,hi'⟩ := hu hvis
  obtain ⟨j,hj,hj'⟩ := hv hvis
  exact ⟨⟨j, hj, (hs.2.2.2 j).resolve_right hj'⟩, ⟨i, hi, (hs.2.2.2 i).resolve_left hi'⟩⟩

private lemma next_diagonals {R : ℝ} {P : Pal} {G : Graph} (h : Laws R P G)
    {y : ℂ} {a b c d : Color} (hs : Split {a,b} {c,d}) (hadj : (G y).Adj a c)
    (hp : ∀ᵐ u : ℝ, Visible R y u → TakesBoth {a,b} {c,d} (P y u)) :
    ∀ᵐ u : ℝ, Neighbor R y u → P y u = {b,c} ∨ P y u = {a,d} := by
  let good := fun u => (P y u = {b,c} ∨ P y u = {a,d})
  have ha := h.avoid y a c hadj
  have hpair : ∀ᵐ u : ℝ, Visible R y u → Visible R y (u + κ) → good u ∧ good (u+κ) := by
    filter_upwards [hp, ha, translated hp κ, translated ha κ, h.rotate y] with u
      hu ha' hv hb' hd h₁ h₂
    exact ⟨crossing_palette hs (hu h₁) (hv h₂) hd (ha' h₁) (hb' h₂),
      crossing_palette hs (hv h₂) (hu h₁) hd.symm (hb' h₂) (ha' h₁)⟩
  filter_upwards [hpair, translated hpair (-κ)] with u hu hv hn
  rcases hn.2 with h₁|h₂
  · exact (hu hn.1 h₁).1
  · rw [← sub_eq_add_neg, sub_add_cancel] at hv
    exact (hv h₂ hn.1).2

/-- A visible essential switch of two complementary pairs is strictly
inside the circle of radius s. This uses the high-radius obstruction
at the *new* center. -/
lemma switch_lt (he : Endpoint) {H s R : ℝ} (hp : Parameters H s R)
    {P : Pal} {G : Graph} (h : Laws R P G) {x : ℂ} {t : ℝ} {a b c d : Color}
    (hab : a ≠ b) (hcd : c ≠ d) (hs : Split {a,b} {c,d}) (ht : Visible R x t)
    (hX : Occurs P x t {a,b}) (hY : Occurs P x t {c,d}) : ‖x + dir t‖ < s := by
  by_contra! hlarge
  obtain ⟨i,hi,j,hj,hij⟩ := h.cross x t _ _ hs ht hX hY
  obtain ⟨b',hib,hi'⟩ := pair_reorder hi hab
  obtain ⟨d',hjd,hj'⟩ := pair_reorder hj hcd
  rw [hi',hj'] at hs
  rw [hi'] at hX
  rw [hj'] at hY
  exact he H s R hp P G h _ hlarge ht _ _ (crossing_split hib hjd hs)
    (next_diagonals h hs hij (next_takes_both h hs hX hY))

private def code (P : Pal) (x : ℂ) (δ : ℝ) (X : Palette) (t : ℝ) : Bool :=
  decide (P x (t + δ) = X)

private lemma lift_occurs {P : Pal} {x : ℂ} {δ γ t : ℝ} {X Y : Palette}
    (hp : ∀ᵐ u : ℝ, u ∈ Ioo (-γ) γ → P x (u + δ) = X ∨ P x (u + δ) = Y)
    (ht : t ∈ Ioo (-γ) γ) (he : Essential (code P x δ X) t) (b : Bool) :
    Occurs P x (t + δ) (if b then X else Y) := by
  intro U hU hu
  let V := (fun u => u + δ) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_id.add continuous_const)
  have hpos := he b (Ioo (-γ) γ ∩ V) (isOpen_Ioo.inter hV) ⟨ht,hu⟩
  apply pos_iff_ne_zero.mpr
  intro hz
  have hz' : volume ((fun u => u + δ) ⁻¹' {u | u ∈ U ∧ P x u = (if b then X else Y)}) = 0 := by
    rw [measure_preimage_add_right, hz]
  apply hpos.ne'
  apply measure_mono_null _ (measure_union_null hz' (ae_iff.mp hp))
  intro u hu'
  obtain ⟨⟨hu₁,hu₂⟩,hu₃⟩ := hu'
  by_cases hstate : P x (u + δ) = X ∨ P x (u + δ) = Y
  · left
    refine ⟨hu₂, ?_⟩
    cases b
    · simpa only [Bool.false_eq_true, ↓reduceIte] using
        hstate.resolve_left (by simpa [code] using hu₃)
    · simpa [code] using hu₃
  · exact .inr (fun f => hstate (f hu₁))

private lemma not_same {p : Palette} (hp : p.Nonempty) : ¬ Disjoint p p := by
  obtain ⟨i,hi⟩ := hp
  exact fun hd => Finset.disjoint_left.mp hd hi hi

/-- Lift the two switches from the binary state on an interval to
actual occurrences of both palettes in the original angle coordinate. -/
lemma paired {R δ γ : ℝ} {P : Pal} {G : Graph} (h : Laws R P G) {x : ℂ}
    {X Y : Palette} (hs : Split X Y) (hw : κ < γ)
    (hvisible : ∀ t ∈ Ioo (-γ) γ, Visible R x (t + δ))
    (hp : ∀ᵐ u : ℝ, Visible R x u → P x u = X ∨ P x u = Y) :
    ∃ t : ℝ, (Visible R x t ∧ Occurs P x t X ∧ Occurs P x t Y) ∧
      (Visible R x (t+κ) ∧ Occurs P x (t+κ) X ∧ Occurs P x (t+κ) Y) := by
  have hk : 0 < κ := by unfold κ; positivity
  have hp' : ∀ᵐ u : ℝ, u ∈ Ioo (-γ) γ → P x (u + δ) = X ∨ P x (u + δ) = Y := by
    filter_upwards [translated hp δ] with u hu ht
    exact hu (hvisible u ht)
  have hflip : ∀ᵐ t : ℝ, t ∈ Ioo (-γ) (γ - κ) →
      code P x δ X t ≠ code P x δ X (t + κ) := by
    filter_upwards [hp', translated hp' κ, translated (h.rotate x) δ] with u hu hv hd ht
    have ht₁ : u ∈ Ioo (-γ) γ := ⟨ht.1, by linarith only [hk,ht.2]⟩
    have ht₂ : u + κ ∈ Ioo (-γ) γ := ⟨by linarith only [hk,ht.1], by linarith only [ht.2]⟩
    rw [add_right_comm u δ κ] at hd
    have hne : X ≠ Y := by
      intro hxy
      have hd' := hs.2.2.1
      rw [← hxy] at hd'
      exact not_same hs.1 hd'
    rcases hu ht₁ with h₁|h₁ <;> rcases hv ht₂ with h₂|h₂ <;> rw [h₁,h₂] at hd
    · exact (not_same hs.1 hd).elim
    · simp [code,h₁,h₂,Ne.symm hne]
    · simp [code,h₁,h₂,Ne.symm hne]
    · exact (not_same hs.2.1 hd).elim
  obtain ⟨t, ht, ht', he, he'⟩ := Switch.PairedSwitch γ κ hk hw _ hflip
  have ht₁ : t ∈ Ioo (-γ) γ := ⟨ht.1, by linarith only [hk,ht.2]⟩
  refine ⟨t + δ, ⟨hvisible t ht₁, lift_occurs hp' ht₁ he true,
      lift_occurs hp' ht₁ he false⟩, ?_⟩
  rw [add_right_comm t δ κ]
  exact ⟨hvisible _ ht', lift_occurs hp' ht' he' true, lift_occurs hp' ht' he' false⟩

end Problems.DiskFive.Forest.Step
