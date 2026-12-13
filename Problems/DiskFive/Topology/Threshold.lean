/- Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1,
   lean/OAI/Geometry/PlaneColoring/GraphRealization.lean (Apache-2.0).
   Changes: four-colour specialization of the threshold and chart lemmas,
   including the normalizing bound 1/4 and the 16 ordered pairs. -/
import Problems.DiskFive.Topology.ForestStatement
import Problems.DiskFive.OAI.Geometry.PlaneColoring.GraphRealization

open scoped Classical
open Set Filter Topology MeasureTheory
open OAI.EuclideanFiveColor hiding transitionGraph
noncomputable section

namespace Problems.DiskFive.Topology

/-- The manuscript's thresholded and renormalized disk average (equation 22). -/
def weight4 (c : ℂ → Fin 4) (ε α : ℝ) (q : ℂ) (i : Fin 4) : ℝ :=
  max (diskAverage c ε i q-α) 0
def total4 (c : ℂ → Fin 4) (ε α : ℝ) (q : ℂ) : ℝ :=
  ∑i,weight4 c ε α q i
def threshold4 (c : ℂ → Fin 4) (ε α : ℝ) (q : ℂ) (i : Fin 4) : ℝ :=
  weight4 c ε α q i / total4 c ε α q
lemma total4_pos {c : ℂ → Fin 4} (hc : Measurable c) {ε α : ℝ}
    (hε : 0<ε) (hα : α<1/4) (q : ℂ) : 0<total4 c ε α q := by
  have hs := diskAverage_sum hc hε q
  have hh : 1-4*α ≤ total4 c ε α q := by
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4)))
      (fun i _ => le_max_left (diskAverage c ε i q-α) 0)
    simpa [total4,weight4,Finset.sum_sub_distrib,hs] using hh
  linarith
lemma threshold4_nonneg {c : ℂ → Fin 4} (hc : Measurable c) {ε α : ℝ}
    (hε : 0<ε) (hα : α<1/4) (q : ℂ) (i : Fin 4) : 0≤threshold4 c ε α q i :=
  div_nonneg (le_max_right _ _) (total4_pos hc hε hα q).le
lemma threshold4_sum {c : ℂ → Fin 4} (hc : Measurable c) {ε α : ℝ}
    (hε : 0<ε) (hα : α<1/4) (q : ℂ) : ∑i,threshold4 c ε α q i=1 := by
  unfold threshold4
  rw [←Finset.sum_div]
  exact div_self (total4_pos hc hε hα q).ne'
lemma threshold4_pos {c : ℂ → Fin 4} (hc : Measurable c) {ε α : ℝ}
    (hε : 0<ε) (hα : α<1/4) (q : ℂ) (i : Fin 4) :
    0<threshold4 c ε α q i ↔ α<diskAverage c ε i q := by
  rw [threshold4,div_pos_iff_of_pos_right (total4_pos hc hε hα q)]
  simp [weight4]
lemma continuous_threshold4 {c : ℂ → Fin 4} (hc : Measurable c) {ε α : ℝ}
    (hε : 0<ε) (hα : α<1/4) : Continuous (threshold4 c ε α) := by
  have hw (i : Fin 4) : Continuous (fun q => weight4 c ε α q i) :=
    ((diskAverage_lipschitz hc hε i).continuous.sub continuous_const).max continuous_const
  have ht : Continuous (total4 c ε α) := continuous_finsetSum _ (fun i _ => hw i)
  exact continuous_pi fun i => (hw i).div ht (fun q => (total4_pos hc hε hα q).ne')
lemma threshold4_mem_forest {c : ℂ → Fin 4} (hc : Measurable c) {ε α : ℝ}
    (hε : 0<ε) (hα : α<1/4) (q : ℂ) {G : SimpleGraph (Fin 4)} (hG : G.IsAcyclic)
    (hb : ∀i j,i≠j → α<diskAverage c ε i q → α<diskAverage c ε j q → G.Adj i j) :
    threshold4 c ε α q∈graphRealization G := by
  apply simplex_mem_forest hG (threshold4_nonneg hc hε hα q) (threshold4_sum hc hε hα q)
  intro i j hij hi hj
  exact hb i j hij ((threshold4_pos hc hε hα q i).mp hi) ((threshold4_pos hc hε hα q j).mp hj)

/-- A genuine local forest chart; its exception disks have arbitrarily small total
radius at sufficiently small averaging scale. -/
theorem chart4 {c : ℂ → Fin 4} (hc : Measurable c) {α : ℝ}
    (hα : 0<α) (hα' : α<1/4) (x : ℂ) (hf : (transitionGraph c x).IsAcyclic) :
    ∃s>0,∀η>0,∃δ>0,∀ε,0<ε → ε<δ → ∃C : Finset ℂ,
      (C.card:ℝ)*(α*ε/4)<η ∧ ∀q∈Metric.ball x s,
      q∉⋃z∈C,Metric.ball z (α*ε/4) → threshold4 c ε α q∈graphRealization (transitionGraph c x) := by
  have hall : ∀p : Fin 4 × Fin 4,∃R>0, p.1≠p.2 → ¬TransitionEdge c p.1 p.2 x →
      ∀s<R,∀η>0,∃δ>0,∀ε,0<ε → ε<δ → ∃C : Finset ℂ,
        (∀q∈Metric.ball x s,α<diskAverage c ε p.1 q → α<diskAverage c ε p.2 q →
          ∃z∈C,q∈Metric.ball z (α*ε/4)) ∧ (C.card:ℝ)*(α*ε/4)<η := by
    intro p
    by_cases hp : p.1≠p.2 ∧ ¬TransitionEdge c p.1 p.2 x
    · obtain ⟨R,hR,hcov⟩ := missing_edge_disk_cover hc hp.1 hp.2
      exact ⟨R,hR,fun _ _ s hs η hη => hcov s hs α hα η hη⟩
    · exact ⟨1,by norm_num,fun h₁ h₂ => False.elim (hp ⟨h₁,h₂⟩)⟩
  choose R hR hcov using hall
  obtain ⟨s,hs,hsR⟩ := finite_pos_lt R hR
  refine ⟨s,hs,fun η hη => ?_⟩
  let P (p : Fin 4 × Fin 4) (ε : ℝ) : Prop := ∃C : Finset ℂ,
    (C.card:ℝ)*(α*ε/4)<η/16 ∧ (p.1≠p.2 → ¬TransitionEdge c p.1 p.2 x →
      ∀q∈Metric.ball x s,α<diskAverage c ε p.1 q → α<diskAverage c ε p.2 q →
        ∃z∈C,q∈Metric.ball z (α*ε/4))
  have hP : ∀p,∃δ>0,∀ε,0<ε → ε<δ → P p ε := by
    intro p
    by_cases hp : p.1≠p.2 ∧ ¬TransitionEdge c p.1 p.2 x
    · obtain ⟨δ,hδ,hd⟩ := hcov p hp.1 hp.2 s (hsR p) (η/16) (by positivity)
      refine ⟨δ,hδ,fun ε hε hεδ => ?_⟩
      obtain ⟨C,hC,hCr⟩ := hd ε hε hεδ
      exact ⟨C,hCr,fun _ _ => hC⟩
    · refine ⟨1,by norm_num,fun ε _ _ => ⟨∅,by simpa using (show 0<η/16 by positivity),?_⟩⟩
      exact fun h₁ h₂ => False.elim (hp ⟨h₁,h₂⟩)
  obtain ⟨δ,hδ,hd⟩ := finite_small_scale P hP
  refine ⟨δ,hδ,fun ε hε hεδ => ?_⟩
  choose C hCr hC using hd ε hε hεδ
  let T := Finset.univ.biUnion C
  have hr : 0≤α*ε/4 := by positivity
  refine ⟨T,?_,?_⟩
  · have hcard : (T.card:ℝ)≤∑p : Fin 4 × Fin 4,((C p).card:ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := Finset.univ) (t := C))
    have hsum : (∑p : Fin 4 × Fin 4,((C p).card:ℝ)*(α*ε/4))<∑_p : Fin 4 × Fin 4,η/16 :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun p _ => hCr p)
    have hb := mul_le_mul_of_nonneg_right hcard hr
    rw [Finset.sum_mul] at hb
    have hsum' : (∑p : Fin 4 × Fin 4,((C p).card:ℝ)*(α*ε/4))<16*(η/16) := by simpa using hsum
    exact hb.trans_lt (by linarith [hsum'])
  · intro q hq hqT
    apply threshold4_mem_forest hc hε hα' q hf
    intro i j hij hi hj
    by_contra he
    obtain ⟨z,hz,hqz⟩ := hC (i,j) hij he q hq hi hj
    apply hqT
    exact mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,hz⟩,hqz⟩⟩

/-- Compact local forest control with one Lebesgue radius, chosen before the hole
budget and the disk-average scale. The resulting forest controls the WHOLE nearby
ball off the common exception disks, not merely the compact set. -/
theorem compact_charts4 {c : ℂ → Fin 4} (hc : Measurable c) {α : ℝ}
    (hα : 0<α) (hα' : α<1/4) (M : Set ℂ) (hM : IsCompact M)
    (hf : ∀x∈M,(transitionGraph c x).IsAcyclic) :
    ∃l>0,∀η>0,∃δ>0,∀ε,0<ε → ε<δ → ∃C : Finset ℂ,
      (C.card:ℝ)*(α*ε/4)<η ∧ ∀a∈M,∃G : SimpleGraph (Fin 4),G.IsAcyclic ∧
      ∀q∈Metric.ball a l,q∉⋃z∈C,Metric.ball z (α*ε/4) → threshold4 c ε α q∈graphRealization G := by
  choose s hs hchart using fun x : M => chart4 hc hα hα' x.val (hf x.val x.property)
  have hcover : M⊆⋃x : M,Metric.ball x.val (s x) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (hs _)⟩
  obtain ⟨S,hS⟩ := hM.elim_finite_subcover (fun x : M => Metric.ball x.val (s x))
    (fun _ => Metric.isOpen_ball) hcover
  have hS' : M⊆⋃x : S,Metric.ball x.val.val (s x.val) := by
    intro x hx
    obtain ⟨a,ha⟩ := mem_iUnion.mp (hS hx)
    obtain ⟨haS,hxa⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨⟨a,haS⟩,hxa⟩
  obtain ⟨l,hl,hleb⟩ := lebesgue_number_lemma_of_metric hM (fun _ => Metric.isOpen_ball) hS'
  refine ⟨l,hl,fun η hη => ?_⟩
  let β := η/((S.card:ℝ)+1)
  have hβ : 0<β := div_pos hη (by positivity)
  let P (x : S) (ε : ℝ) : Prop := ∃C : Finset ℂ,
    (C.card:ℝ)*(α*ε/4)<β ∧ ∀q∈Metric.ball x.val.val (s x.val),
      q∉⋃z∈C,Metric.ball z (α*ε/4) → threshold4 c ε α q∈graphRealization (transitionGraph c x.val.val)
  obtain ⟨δ,hδ,hd⟩ := finite_small_scale P (fun x => hchart x.val β hβ)
  refine ⟨δ,hδ,fun ε hε hεδ => ?_⟩
  choose C hCr hC using hd ε hε hεδ
  let T := Finset.univ.biUnion C
  refine ⟨T,?_,?_⟩
  · have hcard : (T.card:ℝ)≤∑p : S,((C p).card:ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := Finset.univ) (t := C))
    have hb := mul_le_mul_of_nonneg_right hcard (show 0≤α*ε/4 by positivity)
    rw [Finset.sum_mul] at hb
    have hsum := Finset.sum_le_sum (s:=(Finset.univ : Finset S)) (fun p _ => (hCr p).le)
    have hsum' : (∑p:S,((C p).card:ℝ)*(α*ε/4))≤(S.card:ℝ)*β := by simpa using hsum
    have hβeq : β*((S.card:ℝ)+1)=η := div_mul_cancel₀ η (by positivity)
    exact hb.trans hsum' |>.trans_lt (by nlinarith)
  · intro a ha
    obtain ⟨x,hx⟩ := hleb a ha
    refine ⟨transitionGraph c x.val.val,hf x.val.val x.val.property,fun q hq hqT => ?_⟩
    apply hC x q (hx hq)
    intro hh
    obtain ⟨z,hz⟩ := mem_iUnion.mp hh
    obtain ⟨hzC,hqz⟩ := mem_iUnion.mp hz
    exact hqT (mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,hzC⟩,hqz⟩⟩)

end Problems.DiskFive.Topology
end
