import Problems.DiskFive.Forest.Sampling
import Problems.DiskFive.OAI.Geometry.PlaneColoring.BoundaryTrace

/-!
A label that is absent throughout an open set cannot have positive mass in
any limiting trace whose endpoint lies there. The proof uses compact patches
to obtain uniformity in a moving center and radius. The same reasoning
works without pointwise regularity of the coloring.
-/
noncomputable section
namespace Problems.DiskFive.Forest.Sampling

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
open OAI.EuclideanFiveColor
open Problems.DiskFive.PaletteStatement

variable (c : ℂ → Fin 20) (hc : Measurable c)

lemma trace_absent_patch {x : ℂ} {W : Set ℂ} (ho : IsOpen W)
    {K : Set Angles} (hk : IsCompact K) (hs : ∀ t ∈ K, x + direction t ∈ W)
    {j : Fin 20} (hj : ∀ z ∈ W, c z ≠ j) {b : TraceVector 20}
    (hb : IsTrace c hc x b) :
    ∀ᵐ t ∂angularMeasure, t ∈ K → traceValue b j t = 0 := by
  obtain ⟨y,r,_,hy,hr,ht⟩ := trace_realization c hc hb
  let U : Set ((ℂ × ℝ) × Angles) :=
    {p | p.1.1 + (p.1.2 : ℂ) * direction p.2 ∈ W}
  have hu : IsOpen U := ho.preimage
    ((continuous_fst.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).mul
        (direction_continuous.comp continuous_snd)))
  obtain ⟨V,T,hv,_,hx,hkt,hvt⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (x,(1:ℝ)))) hk hu (by
      rintro ⟨a,t⟩ ⟨ha,ha'⟩
      change a = (x,1) at ha
      subst a
      change x + ((1:ℝ) : ℂ) * direction t ∈ W
      simpa only [Complex.ofReal_one,one_mul] using hs t ha')
  have he := (hy.prodMk_nhds hr).eventually (hv.mem_nhds (hx (mem_singleton _)))
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  have ht' := ht.comp (tendsto_add_atTop_nat N)
  apply weak_limit_zero_on (f := fun n => sample c hc (y (n+N)) (r (n+N)) j)
    hk.measurableSet _ ((trace_bounds c hc hb).1 j)
  · intro n
    filter_upwards [sample_ae c hc (y (n+N)) (r (n+N)) j] with t hsm htk
    have hw : y (n+N) + (r (n+N) : ℂ) * direction t ∈ W :=
      hvt (show ((y (n+N),r (n+N)),t) ∈ V ×ˢ T from
        ⟨hN (n+N) (Nat.le_add_left _ _),hkt htk⟩)
    rw [hsm]
    exact if_neg (hj _ hw)
  · simpa only [Function.comp_apply,traceValue_sampleCode] using traceCode_tendsto_iff.mp ht' j

lemma palette_absent {x : ℂ} {W : Set ℂ} (ho : IsOpen W)
    {j : Fin 20} (hj : ∀ z ∈ W, c z ≠ j) :
    ∀ᵐ t ∂angularMeasure, x + direction t ∈ W → j ∉ palette c hc x t := by
  apply ae_of_locally_ae angularMeasure (S := {t | x + direction t ∈ W})
  intro t ht
  have hw := (ho.preimage (continuous_const.add direction_continuous :
    Continuous (fun u => x + direction u))).mem_nhds ht
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hw
  refine ⟨Metric.ball t δ,Metric.isOpen_ball,Metric.mem_ball_self hδ,?_⟩
  have ha : ∀ᵐ u ∂angularMeasure, ∀ b ∈ paletteGenerators c hc x j,
      u ∈ Metric.closedBall t δ → traceValue b.1 j u = 0 :=
    (ae_ball_iff (paletteGenerators_countable c hc x j)).mpr fun b _ =>
      trace_absent_patch c hc ho (isCompact_closedBall t δ) (fun _ h => hsub h) hj b.2
  filter_upwards [ha] with u hu hub hjp
  obtain ⟨b,hb,hpos⟩ := Set.mem_iUnion₂.mp ((mem_palette c hc x u j).mp hjp)
  exact (show 0 < traceValue b.1 j u from hpos).ne' (hu b hb (Metric.ball_subset_closedBall hub))

variable {R : ℝ} {d : ℂ → Fin 4}

theorem visible_labels (h : Inside c R d) (x : ℂ) :
    ∀ᵐ t : ℝ, Visible R x t → ∀ j ∈ palette c hc x (t : Angles), ∃ i : Color, embed i = j := by
  have hh (j : Fin 20) : ∀ᵐ t ∂angularMeasure,
      x + direction t ∈ Metric.ball (0:ℂ) R →
      j ∈ palette c hc x t → ∃ i : Color, embed i = j := by
    by_cases hi : ∃ i : Color, embed i = j
    · exact Eventually.of_forall fun _ _ _ => hi
    have hj : ∀ z ∈ Metric.ball (0:ℂ) R, c z ≠ j :=
      fun z hz he => hi ⟨d z,(h z hz).symm.trans he⟩
    filter_upwards [palette_absent c hc (x := x) Metric.isOpen_ball hj] with t ht hv hp
    exact (ht hv hp).elim
  filter_upwards [angleMk_quasiMeasurePreserving.ae (ae_all_iff.mpr hh)] with t ht hv j hp
  exact ht j (by simpa only [direction_real,in_ball_iff,Visible,dir] using hv) hp

def lift (X : Palette) : Finset (Fin 20) := X.image embed

lemma lift_contains {X : Palette} (i : Color) (hi : i ∈ X) : embed i ∈ lift X :=
  Finset.mem_image_of_mem _ hi

lemma lift_mem {X : Palette} {i : Color} (h : embed i ∈ lift X) : i ∈ X := by
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
  exact embed_inj he ▸ hj

theorem law_follower (hw : WeakColoring 20 c) (h : Inside c R d)
    (x : ℂ) (t : ℝ) (X : Palette) (he : Occurs (cut c hc) x t X) :
    ∀ᵐ u : ℝ, Visible R (x + dir t) u →
      ∃ i ∈ cut c hc (x + dir t) u, i ∉ X := by
  let A : Set ℝ := ⋂ i ∈ X, liftPalette c hc x (embed i)
  have ha : RealState hc x A (lift X) := by
    refine ⟨MeasurableSet.biInter (Finset.countable_toSet X)
      (fun i _ => liftPalette_measurable c hc x (embed i)),?_⟩
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact Eventually.of_forall fun u hu => Set.mem_iInter₂.mp hu i hi
  have ht : t ∈ (volume.restrict A).support := by
    apply (Measure.mem_support_iff_forall t).mpr
    intro U hU
    obtain ⟨V,hvu,hvo,htv⟩ := mem_nhds_iff.mp hU
    apply lt_of_lt_of_le (he V hvo htv)
    apply le_trans _ (measure_mono hvu)
    rw [Measure.restrict_apply hvo.measurableSet]
    apply measure_mono
    rintro u ⟨hu,heq⟩
    exact ⟨hu,Set.mem_iInter₂.mpr fun i hi =>
      (mem_cut_lift c hc x u i).mp (by rw [heq]; exact hi)⟩
  obtain ⟨b,hb,hj⟩ := state_support_avoiding_trace c hc hw ha ht
  have hf := angleMk_quasiMeasurePreserving.ae (avoiding_trace_palette c hc hb hj)
  simp only [direction_real] at hf
  filter_upwards [hf,visible_labels c hc h (x + dir t)] with u hu h₀ hv
  by_contra! hnone
  apply hu
  intro j hm
  obtain ⟨i,rfl⟩ := h₀ hv j hm
  exact lift_contains i (hnone i ((mem_cut c hc _ u i).mpr hm))

end Problems.DiskFive.Forest.Sampling
