import Problems.DiskFive.Topology.Support
import Problems.DiskFive.Topology.Relabel
import Problems.DiskFive.Topology.SmallHoles

/-!
## From a graph map to a cover with closed-set estimates

Use the threshold 1/10. Each point in a label closure either has a
large disk average or belongs to a closed hole with such a witness.
Small holes intersecting the boundary of the annulus are allowed.
-/

open scoped Classical
open Set Filter Topology TopologicalSpace MeasureTheory
open Problems.DiskFive.CoverStatement
open OAI.EuclideanFiveColor hiding transitionGraph

namespace Problems.DiskFive.Topology

structure AtScale (c : ℂ → Fin 4) (t : ℝ) where
  ε : ℝ
  ε_pos : 0 < ε
  ε_lt : ε < t
  disks : Finset MarkedDisk
  rad : ∀ d ∈ disks, 0 < d.radius
  small : (∑ d ∈ disks, d.radius) < t
  U : Fin 4 → Set ℂ
  cover : LocallyCovered U
  order : OrderTwo U
  rel_open : ∀ i z, z ∈ annulus → z ∈ U i → U i ∈ 𝓝[annulus] z
  witness : ∀ i z, z ∈ closure (U i) →
    1/10 ≤ diskAverage c ε i z ∨
    ∃ d ∈ disks, z ∈ d.closedBall ∧ ∃ y ∈ d.closedBall, 1/10 ≤ diskAverage c ε i y

private lemma has_pos {p : Fin 4 → ℝ} (hp : ∑ i, p i = 1) : ∃ i, 0 < p i := by
  by_contra! h
  have hn := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
  rw [hp] at hn
  norm_num at hn

private lemma has_two {p : Fin 4 → ℝ} {G : SimpleGraph (Fin 4)}
    (hp : p ∈ graphRealization G) : ∃ a b, ∀ i, 0 < p i → i = a ∨ i = b := by
  obtain ⟨a,b,_,t,_,rfl⟩ := hp
  refine ⟨a,b,fun i hi => ?_⟩
  by_contra! hn
  simp [graphEdgePoint_apply,hn.1,hn.2] at hi

theorem atScale_exists {c : ℂ → Fin 4} (hc : Measurable c)
    (hf : ∀ x ∈ annulus, (transitionGraph c x).IsAcyclic)
    {t : ℝ} (ht : 0 < t) : Nonempty (AtScale c t) := by
  have hα : (0:ℝ) < 1/10 := by norm_num
  have hα' : (1:ℝ)/10 < 1/4 := by norm_num
  obtain ⟨ε,hε,hεt,S,hrad,hdis,htot,g,hg⟩ :=
    compact_hole_map hc hα hα' annulus annulus_compact hf ht
  obtain ⟨V,hV,hord,hop,hcoord⟩ := coordinates_cover (fun z => (g z).val)
    (continuous_subtype_val.comp g.continuous)
    (fun z => has_pos (graphRealization_sum (g z).property))
    (fun z => has_two (g z).property)
  let P (i : Fin 4) := {z : ℂ | 1/10 ≤ diskAverage c ε i z}
  let D (d : S) := d.val.closedBall
  let O (d : S) := d.val.ball
  have hP (i : Fin 4) : IsClosed (P i) :=
    isClosed_le continuous_const (diskAverage_lipschitz hc hε i).continuous
  have hdis' (d e : S) (z : ℂ) (hd : z ∈ D d) (he : z ∈ D e) : d = e := by
    apply Subtype.ext
    by_contra hne
    exact Set.disjoint_left.mp (hdis d.property e.property hne) hd he
  have hact (d : S) : ∃ i, (D d ∩ P i).Nonempty := by
    obtain ⟨i,hi⟩ := has_pos (threshold4_sum hc hε hα' d.val.center)
    exact ⟨i,d.val.center,Metric.mem_closedBall_self (hrad _ d.property).le,
      ((threshold4_pos hc hε hα' d.val.center i).mp hi).le⟩
  have hw (i : Fin 4) (z : ℂ) (hz : z ∈ V i) : z ∈ P i ∨ ∃ d : S, z ∈ O d := by
    by_cases hh : z ∈ diskHoles S
    · obtain ⟨d,hd,hzd⟩ := mem_diskHoles.mp hh
      exact Or.inr ⟨⟨d,hd⟩,hzd⟩
    obtain ⟨hza,hi⟩ := hcoord i z hz
    rw [hg ⟨z,hza⟩ hh] at hi
    exact Or.inl ((threshold4_pos hc hε hα' z i).mp hi).le
  obtain ⟨U,hU,horder,hrel,hclosure⟩ := relabel_disks P hP D O
    (fun _ => Metric.isClosed_closedBall) (fun _ => Metric.isOpen_ball)
    (fun _ => Metric.ball_subset_closedBall) hdis' hact V hV hord hop hw
  refine ⟨⟨ε,hε,hεt,S,hrad,htot,U,hU,horder,hrel,?_⟩⟩
  intro i z hz
  rcases hclosure i z hz with h | ⟨d,hd,y,hy,hp⟩
  · exact Or.inl h
  · exact Or.inr ⟨d.val,d.property,hd,y,hy,hp⟩

namespace AtScale

variable {c : ℂ → Fin 4} {t : ℝ} (a : AtScale c t)

lemma small_witness (i : Fin 4) (z : ℂ) (hz : z ∈ closure (a.U i)) :
    ∃ y, dist z y ≤ 2*t ∧ 1/10 ≤ diskAverage c a.ε i y := by
  rcases a.witness i z hz with h | ⟨d,hd,hzd,y,hyd,h⟩
  · exact ⟨z,by rw [dist_self]; linarith [a.ε_pos,a.ε_lt],h⟩
  · have hrad := MarkedDisk.radius_le_sum (fun e he => (a.rad e he).le) hd
    change dist z d.center ≤ d.radius at hzd
    change dist y d.center ≤ d.radius at hyd
    rw [dist_comm y d.center] at hyd
    exact ⟨y,by linarith [dist_triangle z d.center y,a.small],h⟩

lemma witness_measure (hc : Measurable c) (i : Fin 4) (z : ℂ) (hz : z ∈ closure (a.U i)) :
    ∃ y, dist z y ≤ 2*t ∧ 0 < volume (Metric.ball y t ∩ {w | c w = i}) := by
  obtain ⟨y,hy,hp⟩ := a.small_witness i z hz
  refine ⟨y,hy,?_⟩
  have hle : Metric.ball y a.ε ∩ {w | c w = i} ⊆ Metric.ball y t ∩ {w | c w = i} :=
    inter_subset_inter_left _ (Metric.ball_subset_ball a.ε_lt.le)
  apply lt_of_lt_of_le _ (measure_mono hle)
  by_contra! hzero
  have h0 := nonpos_iff_eq_zero.mp hzero
  rw [diskAverage_area hc,Measure.real,h0] at hp
  norm_num at hp

lemma unit_witness (i : Fin 4) (z q : ℂ) (hq : q ∈ closure (a.U i))
    (hu : dist z q = 1) (hz : z ∉ holeAnnuli a.disks) :
    1/10 ≤ diskAverage c a.ε i q := by
  rcases a.witness i q hq with h | ⟨d,hd,hqd,_⟩
  · exact h
  · exact False.elim (hz (mem_iUnion.mpr ⟨d,mem_iUnion.mpr
      ⟨hd,unit_from_disk_mem_annulus hqd hu⟩⟩))

end AtScale
end Problems.DiskFive.Topology
