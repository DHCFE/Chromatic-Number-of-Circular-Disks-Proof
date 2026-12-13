import Problems.DiskFive.Forest.Statement
import Problems.DiskFive.Palette
import Problems.DiskFive.OAI.Geometry.PlaneColoring.BinaryPalettes

/-!
Localizing the angular laws of OAI.EuclideanFiveColor. The auxiliary plane
coloring has twenty labels. Exactly four are available inside the open disk.
This module proves the real-angle disjointness, spare color and size bounds.
-/
noncomputable section
namespace Problems.DiskFive.Forest.Sampling

open Set MeasureTheory Filter Topology
open OAI.EuclideanFiveColor
open Problems.DiskFive.PaletteStatement

def embed (i : Fin 4) : Fin 20 := Fin.castLE (by decide : 4 ≤ 20) i

theorem embed_inj : Function.Injective embed := by
  intro i j hij
  exact Fin.ext (congrArg (@Fin.val 20) hij)

variable (c : ℂ → Fin 20) (hc : Measurable c)

def cut : Pal := by
  classical
  exact fun x t =>
    Finset.univ.filter fun i => (t : Angles) ∈ paletteSet c hc x (embed i)

theorem mem_cut (x : ℂ) (t : ℝ) (i : Color) :
    i ∈ cut c hc x t ↔ embed i ∈ palette c hc x (t : Angles) := by
  simp [cut]

theorem mem_cut_lift (x : ℂ) (t : ℝ) (i : Color) :
    i ∈ cut c hc x t ↔ t ∈ liftPalette c hc x (embed i) := by
  simp [cut, liftPalette]

theorem full_rotate (hw : WeakColoring 20 c) (x : ℂ) :
    ∀ᵐ t : ℝ, Disjoint (palette c hc x (t : Angles))
      (palette c hc x ((t + κ : ℝ) : Angles)) := by
  filter_upwards [ae_all_iff.mpr (palette_sixty_real c hc hw x)] with t ht
  refine Finset.disjoint_left.mpr ?_
  exact fun i hi hj => ht i ((mem_palette c hc x _ _).mp hi) ((mem_palette c hc x _ _).mp hj)

theorem law_rotate (hw : WeakColoring 20 c) (x : ℂ) :
    ∀ᵐ t : ℝ, Disjoint (cut c hc x t) (cut c hc x (t + κ)) := by
  filter_upwards [full_rotate c hc hw x] with t ht
  exact Finset.disjoint_left.mpr fun i hi hj => Finset.disjoint_left.mp ht
    ((mem_cut c hc x t i).mp hi) ((mem_cut c hc x _ i).mp hj)

theorem excluded (hw : WeakColoring 20 c) (x : ℂ) :
    ∀ᵐ t : ℝ, ∀ᵐ u : ℝ, c (x + dir t + dir u) ∉
      palette c hc x (t : Angles) ∪ palette c hc x (u : Angles) := by
  have he := Measure.ae_ae_of_ae_prod (palette_transfer_pair c hc hw x)
  apply (angleMk_quasiMeasurePreserving.ae he).mono
  intro t ht
  apply (angleMk_quasiMeasurePreserving.ae ht).mono
  intro u hu
  simpa only [angularSum, Complex.ofReal_one, one_mul, direction_real, dir] using hu

def Inside (R : ℝ) (d : ℂ → Fin 4) : Prop :=
  ∀ z ∈ Metric.ball (0:ℂ) R, c z = embed (d z)

theorem in_ball_iff (y : ℂ) (R : ℝ) :
    y ∈ Metric.ball (0 : ℂ) R ↔ ‖y‖ < R := by simp

variable {R : ℝ} {d : ℂ → Fin 4}

theorem law_spare (hw : WeakColoring 20 c) (h : Inside c R d) (x : ℂ) :
    ∀ᵐ t : ℝ, ∀ᵐ u : ℝ,
      Visible R (x + dir t) u → Spare (cut c hc x t) (cut c hc x u) := by
  apply (excluded c hc hw x).mono
  intro t ht
  filter_upwards [ht] with u hu hv
  rw [h _ ((in_ball_iff _ R).mpr hv), Finset.mem_union, not_or] at hu
  exact ⟨d (x + dir t + dir u), mt (mem_cut c hc x t _).mp hu.1,
    mt (mem_cut c hc x u _).mp hu.2⟩

theorem dir_cont : Continuous dir := continuous_subtype_val.comp Circle.exp.continuous

theorem take_pair (y : ℂ) {P : ℝ → Prop} (ha : ∀ᵐ t : ℝ, P t)
    (hv : ∃ u : ℝ, Visible R y u ∧ Visible R y (u + κ)) :
    ∃ u : ℝ, Visible R y u ∧ Visible R y (u + κ) ∧ P u ∧ P (u + κ) := by
  let U := {u : ℝ | Visible R y u ∧ Visible R y (u + κ)}
  have ho : IsOpen U := by
    exact (isOpen_lt (continuous_const.add dir_cont).norm continuous_const).inter
      (isOpen_lt (continuous_const.add (dir_cont.comp (continuous_id.add_const κ))).norm
        continuous_const)
  have hp := ho.measure_pos (volume : Measure ℝ) hv
  have hb := (measurePreserving_add_right volume κ).quasiMeasurePreserving.ae ha
  obtain ⟨u,hu,h₀,h₁⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp.ne'
    (ae_restrict_of_ae (ha.and hb))
  exact ⟨u,hu.1,hu.2,h₀,h₁⟩

theorem law_room (hw : WeakColoring 20 c) (h : Inside c R d) (x : ℂ) :
    ∀ᵐ t : ℝ,
      (∃ u : ℝ, Visible R (x + dir t) u ∧ Visible R (x + dir t) (u + κ)) →
        (cut c hc x t).card ≤ 2 := by
  have ht := angleMk_quasiMeasurePreserving.ae (ae_circle_typicalSampling c hc x)
  filter_upwards [excluded c hc hw x, ht] with t ht hs hv
  let y := x + dir t
  have hs' : TypicalSampling c y 1 := by
    simpa only [y,dir,direction_real] using hs
  have hp : ∀ᵐ u : ℝ, c (y + dir u) ∈ palette c hc y (u : Angles) := by
    filter_upwards [angleMk_quasiMeasurePreserving.ae
      (typical_sample_palette c hc hs')] with u hu
    rw [mem_palette]
    simpa only [direction_real,dir] using hu
  obtain ⟨u,h₁,h₂,⟨⟨he₁,hp₁⟩,hd⟩,⟨he₂,hp₂⟩,_⟩ :=
    take_pair y ((ht.and hp).and (full_rotate c hc hw y)) hv
  have hn : c (y + dir u) ≠ c (y + dir (u + κ)) := by
    intro he
    exact Finset.disjoint_left.mp hd hp₁ (he.symm ▸ hp₂)
  have ha := h _ ((in_ball_iff _ R).mpr h₁)
  have hb := h _ ((in_ball_iff _ R).mpr h₂)
  refine Problems.DiskFive.Palette.Room _ (d (y + dir u)) (d (y + dir (u + κ))) ?_ ?_ ?_
  · exact fun e => hn (ha.trans ((congrArg embed e).trans hb.symm))
  · intro he
    apply he₁
    refine Finset.mem_union_left _ ?_
    rw [show x + dir t = y from rfl, ha]
    exact (mem_cut c hc _ _ _).mp he
  · intro he
    apply he₂
    refine Finset.mem_union_left _ ?_
    rw [show x + dir t = y from rfl, hb]
    exact (mem_cut c hc _ _ _).mp he

end Problems.DiskFive.Forest.Sampling
