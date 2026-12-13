/- The construction adapts the small_hole_map argument of openai/math at
   0a7d702ba75db81ba09de7600adeefcd637588c1,
   lean/OAI/Geometry/PlaneColoring/HoleApproximation.lean (Apache-2.0).
   Changes: four colours, any compact forest locus, no cyclic cores,
   forest charts centred on the locus even for disks crossing its boundary. -/
import Problems.DiskFive.Topology.Threshold
import Problems.DiskFive.OAI.Geometry.PlaneColoring.HoleApproximation

open scoped Classical
open Set Filter Topology MeasureTheory ContinuousMap
open OAI.EuclideanFiveColor hiding transitionGraph
open OAI.EuclideanFiveColor.MarkedDisk

namespace Problems.DiskFive.Topology

/-- A small-hole approximation on an arbitrary compact forest locus. The
total radii and the averaging scale can be made small simultaneously. -/
theorem compact_hole_map {c : ℂ → Fin 4} (hc : Measurable c) {α : ℝ}
    (hα : 0 < α) (hα' : α < 1/4)
    (A : Set ℂ) (hA : IsCompact A)
    (hf : ∀ x ∈ A, (transitionGraph c x).IsAcyclic)
    {t : ℝ} (ht : 0 < t) :
    ∃ ε, 0 < ε ∧ ε < t ∧ ∃ S : Finset MarkedDisk,
      (∀ d ∈ S, 0 < d.radius) ∧
      (S : Set MarkedDisk).Pairwise (fun a b => Disjoint a.closedBall b.closedBall) ∧
      (∑ d ∈ S, d.radius) < t ∧
      ∃ g : C(↥A, GraphSpace (⊤ : SimpleGraph (Fin 4))),
        ∀ z : ↥A, z.val ∉ diskHoles S → (g z).val = threshold4 c ε α z.val := by
  obtain ⟨l,hl,hcharts⟩ := compact_charts4 hc hα hα' A hA hf
  let κ := min (t/2) (l/4)
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hκt : κ ≤ t/2 := min_le_left _ _
  have hκl : κ ≤ l/4 := min_le_right _ _
  obtain ⟨e,he,hC⟩ := hcharts κ hκ
  let ε := min e t / 2
  have hε : 0 < ε := half_pos (lt_min he ht)
  have hεe : ε < e := (half_lt_self (lt_min he ht)).trans_le (min_le_left _ _)
  have hεt : ε < t := (half_lt_self (lt_min he ht)).trans_le (min_le_right _ _)
  obtain ⟨C,hCr,hCv⟩ := hC ε hε hεe
  let u := α*ε/4
  have hu : 0 < u := by dsimp [u]; positivity
  obtain ⟨S,hS,hdis,hcov,hsum,_⟩ := MarkedDisk.separate
    (initialDisks ∅ C 1 u) (initialDisks_valid ∅ C zero_lt_one hu) hκ
  have hrad : ∀ d ∈ S, 0 < d.radius := fun d hd => (hS d hd).1
  have htot : (∑ d ∈ S, d.radius) < 2*κ := by
    rw [(initialDisks_sum ∅ C 1 u).1] at hsum
    simp only [Finset.card_empty,Nat.cast_zero,zero_mul,zero_add] at hsum
    change (C.card:ℝ)*u < κ at hCr
    linarith
  have hcore : coreHoles S = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨d,hd,hcore,_⟩ := mem_coreHoles.mp hz
    obtain ⟨x,hx,_⟩ := (hS d hd).2 hcore
    exact Finset.notMem_empty _ hx
  have hcover := holes_subset_of_cover hcov
  have hmarked (z : ℂ) (hz : z ∉ diskHoles S) :
      z ∉ ⋃ x ∈ C, Metric.ball x u := by
    intro hh
    obtain ⟨x,hx⟩ := mem_iUnion.mp hh
    obtain ⟨hxC,hzx⟩ := mem_iUnion.mp hx
    exact hz (hcover.1 (initial_marked_cover ∅ C 1 u hxC hzx))
  let f : C(ℂ, Fin 4 → ℝ) := ⟨threshold4 c ε α,continuous_threshold4 hc hε hα'⟩
  have hg : ∀ z ∈ A, z ∉ diskHoles S →
      f z ∈ graphRealization (⊤ : SimpleGraph (Fin 4)) := by
    intro z hz hzS
    obtain ⟨G,_,hq⟩ := hCv z hz
    exact graphRealization_mono le_top (hq z (Metric.mem_ball_self hl) (hmarked z hzS))
  have hb : ∀ d ∈ S, d.core = false → (d.closedBall ∩ A).Nonempty →
      ∃ G : SimpleGraph (Fin 4), G.IsAcyclic ∧
        ∀ z ∈ Metric.sphere d.center d.radius, f z ∈ graphRealization G := by
    rintro d hd _ ⟨a,hda,ha⟩
    obtain ⟨G,hG,hq⟩ := hCv a ha
    refine ⟨G,hG,fun z hz => hq z ?_ (hmarked z (sphere_avoids_holes hdis hd hz))⟩
    have hd' := radius_le_sum (fun b hb => (hrad b hb).le) hd
    change dist z a < l
    change dist a d.center ≤ d.radius at hda
    change dist z d.center = d.radius at hz
    rw [dist_comm a d.center] at hda
    linarith [dist_triangle z d.center a]
  have hfill := fill_noncore_disks A S hrad hdis f hg hb
  rw [hcore,Set.sdiff_empty] at hfill
  exact ⟨ε,hε,hεt,S,hrad,hdis,by linarith,hfill⟩

end Problems.DiskFive.Topology
