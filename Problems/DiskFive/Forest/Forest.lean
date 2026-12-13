import Problems.DiskFive.Forest.ForestGeometry
import Problems.DiskFive.Forest.SwitchCore

/-!
The transition graph on the annulus is a forest. Its only geometric
input beyond the elementary estimates is the high-radius Endpoint lemma.
-/

noncomputable section
namespace Problems.DiskFive.Forest

open Set MeasureTheory PaletteStatement SharpGeometryStatement

namespace Step

private lemma open_visible (R : ℝ) (x : ℂ) : IsOpen {t | Visible R x t} := by
  have hd : Continuous dir := by
    unfold dir
    simp only [Circle.coe_exp]
    fun_prop
  exact isOpen_lt (continuous_const.add hd).norm continuous_const

/-- A fixed color cannot be present at almost every visible angle on
a circle whose visible arc contains a pair separated by κ. -/
private lemma no_common {R : ℝ} {P : Pal} {G : Graph} (h : Laws R P G)
    {x : ℂ} (hpair : ∃ u : ℝ, Visible R x u ∧ Visible R x (u + κ))
    (i : Color) (hi : ∀ᵐ t : ℝ, Visible R x t → i ∈ P x t) : False := by
  let U := {t | Visible R x t}
  let V := U ∩ (fun t => t + κ) ⁻¹' U
  have hV : IsOpen V := (open_visible R x).inter
    ((open_visible R x).preimage (continuous_id.add continuous_const))
  have hv : V.Nonempty := hpair
  have hz : ∀ᵐ t : ℝ, t ∉ V := by
    filter_upwards [hi, translated hi κ, h.rotate x] with t ht hu hd hmem
    exact Finset.disjoint_left.mp hd (ht hmem.1) (hu hmem.2)
  exact (hV.measure_pos volume hv).ne' (by simpa [ae_iff] using hz)

lemma no_triangle {H s R : ℝ} (hp : Parameters H s R) {P : Pal} {G : Graph}
    (h : Laws R P G) {x : ℂ} (hx : x ∈ CoverStatement.annulus) (e : Equiv.Perm Color)
    (h01 : (G x).Adj (e 0) (e 1)) (h12 : (G x).Adj (e 1) (e 2))
    (h20 : (G x).Adj (e 2) (e 0)) : False := by
  have hpair := has_pair hp (by linarith only [hx.1]) (annulus_lt hp hx)
  apply no_common h hpair (e 3)
  filter_upwards [h.room x, h.avoid x _ _ h01, h.avoid x _ _ h12, h.avoid x _ _ h20]
    with t ht h₁ h₂ h₃ hv
  exact triangle_palette e _ (ht (next_pair hp hx hv)) (h₁ hv) (h₂ hv) (h₃ hv)

lemma no_square (he : Endpoint) {H s R : ℝ} (hp : Parameters H s R) {P : Pal} {G : Graph}
    (h : Laws R P G) {x : ℂ} (hx : x ∈ CoverStatement.annulus) (e : Equiv.Perm Color)
    (h01 : (G x).Adj (e 0) (e 1)) (h12 : (G x).Adj (e 1) (e 2))
    (h23 : (G x).Adj (e 2) (e 3)) (h30 : (G x).Adj (e 3) (e 0)) : False := by
  have hstates : ∀ᵐ t : ℝ, Visible R x t → P x t = {e 0,e 2} ∨ P x t = {e 1,e 3} := by
    filter_upwards [h.room x, h.avoid x _ _ h01, h.avoid x _ _ h12,
      h.avoid x _ _ h23, h.avoid x _ _ h30] with t ht h₁ h₂ h₃ h₄ hv
    exact square_palette e _ (ht (next_pair hp hx hv)) (h₁ hv) (h₂ hv) (h₃ hv) (h₄ hv)
  have hsplit := square_split e
  rcases le_or_gt s ‖x‖ with hlarge | hsmall
  · apply he H s R hp P G h x hlarge (annulus_lt hp hx) _ _ hsplit
    filter_upwards [hstates] with t ht hn
    exact ht hn.1
  · obtain ⟨δ, γ, hw, hvisible⟩ := wide_interval hp hx hsmall
    obtain ⟨t, ⟨ht,hX,hY⟩, ⟨hu,hX',hY'⟩⟩ := paired h hsplit hw hvisible hstates
    have h02 : e 0 ≠ e 2 := e.injective.ne (by decide)
    have h13 : e 1 ≠ e 3 := e.injective.ne (by decide)
    exact small_triangle hp t hsmall (switch_lt he hp h h02 h13 hsplit ht hX hY)
      (switch_lt he hp h h02 h13 hsplit hu hX' hY')

end Step

theorem forest_of_endpoint (he : Endpoint) : ForestConclusion := by
  intro H s R hp P G h x hx v p hcycle
  obtain ⟨e, ⟨h01, h12, h20⟩ | ⟨h01, h12, h23, h30⟩⟩ := short_cycle hcycle
  · exact Step.no_triangle hp h hx e h01 h12 h20
  · exact Step.no_square he hp h hx e h01 h12 h23 h30

end Problems.DiskFive.Forest
