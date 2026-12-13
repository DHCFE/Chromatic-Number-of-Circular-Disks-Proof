import Problems.DiskFive.Forest.BridgeStatement
import Problems.DiskFive.Forest.Visibility
import Problems.DiskFive.Forest.Variation

/-!
From weak colorings to the laws of the disk argument.
No restrictions are imposed on values of the original coloring outside
the disk. In particular the auxiliary transition graph is truncated there.
-/
open Set Filter Topology MeasureTheory
open OAI.EuclideanFiveColor
open Problems.DiskFive.PaletteStatement
noncomputable section
namespace Problems.DiskFive.Forest

namespace Sampling
variable (c : ℂ → Fin 20) (hc : Measurable c)
variable {R : ℝ} {d : ℂ → Fin 4}

include hc in
lemma restrict_unit (hw : WeakColoring 20 c) (h : Inside c R d) :
    Topology.LocalUnit d R := by
  intro u hu
  obtain ⟨t,rfl⟩ := direction_exists hu
  filter_upwards [weak_all_directions c hc hw t] with z hz hz₁ hz₂ hsame
  exact hz ((h z hz₁).trans ((congrArg embed hsame).trans (h _ hz₂).symm))

lemma transition_inside (h : Inside c R d) {x : ℂ} {i j : Color}
    (he : (diskGraph R d x).Adj i j) :
    TransitionEdge c (embed i) (embed j) x := by
  by_cases hx : ‖x‖ < R
  swap
  · rw [diskGraph,if_neg hx] at he
    exact False.elim he
  rw [diskGraph,if_pos hx] at he
  change TransitionEdge d i j x at he
  refine ⟨fun hh => he.1 (embed_inj hh),fun r hr => ?_⟩
  let δ := min r ((R - ‖x‖)/3)
  have hδ : 0 < δ := lt_min hr (by linarith)
  apply lt_of_lt_of_le (he.2 δ hδ)
  refine limsup_le_limsup ?_
  have hf : ∀ᶠ w : ℂ in 𝓝[≠] 0, ‖w‖ < δ :=
    (continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖(0:ℂ)‖ < δ from by simpa using hδ))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hf] with w hw
  apply ENNReal.div_le_div_right _ _
  apply measure_mono
  rintro z ⟨hz,hpair⟩
  have hd : ‖z - x‖ < δ := by simpa only [Metric.mem_ball,dist_eq_norm] using hz
  have hz₀ : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
    simpa only [sub_add_cancel] using norm_add_le (z - x) x
  have hz₁ : ‖z‖ < R := by linarith [min_le_right r ((R - ‖x‖)/3)]
  have hz₂ : ‖z + w‖ < R := by linarith [min_le_right r ((R - ‖x‖)/3),norm_add_le z w]
  refine ⟨Metric.ball_subset_ball (min_le_left _ _) hz,?_⟩
  rw [h z ((in_ball_iff _ R).mpr hz₁),h _ ((in_ball_iff _ R).mpr hz₂)]
  exact hpair.imp (fun h₀ => ⟨congrArg embed h₀.1,congrArg embed h₀.2⟩)
    (fun h₀ => ⟨congrArg embed h₀.1,congrArg embed h₀.2⟩)

lemma law_avoid (hw : WeakColoring 20 c) (h : Inside c R d)
    (x : ℂ) (i j : Color) (he : (diskGraph R d x).Adj i j) :
    ∀ᵐ t : ℝ, Visible R x t → ¬cut c hc x t ⊆ {i,j} := by
  have ht := angleMk_quasiMeasurePreserving.ae (edge_palette_not_pair c hc hw
    (transition_inside c h he))
  filter_upwards [ht,visible_labels c hc h x] with t ht he' hv hs
  apply ht
  intro k hk
  obtain ⟨a,rfl⟩ := he' hv k hk
  have ha := hs ((mem_cut c hc x t a).mpr hk)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
  exact ha.imp (congrArg embed) (congrArg embed)

/-- A state occurring essentially at t must intersect every group that
captures almost every color in a neighborhood of its endpoint. -/
lemma occurs_meets (h : Inside c R d) {x : ℂ} {t : ℝ} {X Y : Palette}
    (he : Occurs (cut c hc) x t X) (hv : Visible R x t)
    {r : ℝ} (hr : 0 < r)
    (hy : ∀ᵐ z : ℂ, z ∈ Metric.ball (x + dir t) r → d z ∈ Y) :
    ¬Disjoint X Y := by
  let W := Metric.ball (x + dir t) r ∩ Metric.ball (0:ℂ) R
  have ho : IsOpen W := Metric.isOpen_ball.inter Metric.isOpen_ball
  have hm : x + direction (t : Angles) ∈ W := by
    rw [direction_real]
    exact ⟨Metric.mem_ball_self hr,(in_ball_iff _ R).mpr hv⟩
  have ha : ∀ᵐ z : ℂ, z ∈ W → c z ∈ lift Y := by
    filter_upwards [hy] with z hz hzW
    rw [h z hzW.2]
    exact lift_contains _ (hz hzW.1)
  have hop := ho.preimage (continuous_const.add direction_continuous :
    Continuous (fun u => x + direction u))
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hop.mem_nhds hm)
  have hp := trace_region_palette c hc (x := x)
    (isCompact_closedBall (t : Angles) δ) ho ha (r := fun _ => 1)
    (fun _ => zero_lt_one) tendsto_const_nhds (by
      intro _ a ha'
      simpa only [Complex.ofReal_one,one_mul] using
        (show x+direction a ∈ W from hsub ha'))
  let U := ((↑) : ℝ → Angles) ⁻¹' Metric.ball (t : Angles) δ
  have hu : IsOpen U := Metric.isOpen_ball.preimage (AddCircle.continuous_mk' (2*Real.pi))
  have hv' : t ∈ U := Metric.mem_ball_self hδ
  obtain ⟨u,⟨hu',heq⟩,hg⟩ := ((frequently_ae_mem_iff.mpr (he U hu hv').ne').and_eventually
    (angleMk_quasiMeasurePreserving.ae hp)).exists
  obtain ⟨j,hj⟩ := hg (Metric.ball_subset_closedBall hu')
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_inter.mp hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj₂
  have hi' : i ∈ cut c hc x u := (mem_cut c hc _ _ _).mpr hj₁
  rw [heq] at hi'
  exact fun hdis => Finset.disjoint_left.mp hdis hi' hi

lemma law_cross (h : Inside c R d) (hd : Measurable d)
    (x : ℂ) (t : ℝ) (X Y : Palette) (hs : Split X Y) (hv : Visible R x t)
    (he : Occurs (cut c hc) x t X) (hf : Occurs (cut c hc) x t Y) :
    ∃ i ∈ X, ∃ j ∈ Y, (diskGraph R d (x + dir t)).Adj i j := by
  rw [diskGraph,if_pos (show ‖x + dir t‖ < R from hv)]
  by_contra! hn
  obtain ⟨r,hr,ha|hb⟩ := variation d hd (x + dir t) X Y hs hn
  · exact occurs_meets c hc h hf hv hr ha hs.2.2.1.symm
  · exact occurs_meets c hc h he hv hr hb hs.2.2.1

end Sampling
open Sampling

theorem sampling_bridge : SamplingBridge := by
  rintro R d hd ⟨c,hc,hw,h⟩
  have hi : Inside c R d := h
  exact ⟨restrict_unit c hc hw hi, cut c hc,
    law_rotate c hc hw, law_spare c hc hw hi, law_room c hc hw hi, law_avoid c hc hw hi,
    law_follower c hc hw hi, law_cross c hc hi hd.1⟩

end Problems.DiskFive.Forest
