/- The restriction of the continuum exclusion argument is based on
   openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1,
   lean/OAI/Geometry/PlaneColoring/ContinuumLimits.lean and
   lean/OAI/Geometry/PlaneColoring/HoleApproximation.lean (Apache-2.0).
   This version uses local unit restrictions, estimates on label closures,
   and the support of a second continuum at the same scales. -/
import Problems.DiskFive.Topology.Witness
import Problems.DiskFive.Topology.LocalAverage
import Problems.DiskFive.OAI.Geometry.PlaneColoring.ContinuumLimits

open Set Filter Topology TopologicalSpace MeasureTheory
open Problems.DiskFive.CoverStatement
open OAI.EuclideanFiveColor hiding transitionGraph

namespace Problems.DiskFive.Topology

variable {c : ℂ → Fin 4} {R : ℝ} {t : ℕ → ℝ}

/-- A continuum of a fixed label cannot straddle a unit circle about
a point of that colour's support lying inside the working disk. -/
theorem local_exclusion (hc : Measurable c) (hR : 3/4 < R) (hw : LocalUnit c R)
    (a : ∀ n, AtScale c (t n)) (ht : Tendsto t atTop (𝓝 0))
    {K : ℕ → NonemptyCompacts ℂ} {L : NonemptyCompacts ℂ}
    (hlim : Tendsto K atTop (𝓝 L)) (i : Fin 4)
    (hK : ∀ n, IsPreconnected (K n : Set ℂ) ∧
      (K n : Set ℂ) ⊆ annulus ∩ closure ((a n).U i)) :
    Disjoint (spatialSupport c i) (Straddle (L : Set ℂ) ∩ Metric.ball (0:ℂ) R) := by
  have hε : Tendsto (fun n => (a n).ε) atTop (𝓝 0) :=
    squeeze_zero (fun n => (a n).ε_pos.le) (fun n => (a n).ε_lt.le) ht
  have hsum : Tendsto (fun n => ∑ d ∈ (a n).disks, d.radius) atTop (𝓝 0) :=
    squeeze_zero (fun n => Finset.sum_nonneg (fun d hd => ((a n).rad d hd).le))
      (fun n => (a n).small.le) ht
  have hE := holeAnnuli_tendsto_zero (fun n => (a n).disks)
    (fun n d hd => ((a n).rad d hd).le) hsum
  apply diskAverage_support_exclusion hc hε (fun n => (a n).ε_pos) hE
    (show (0:ℝ) < 1/10 by norm_num) ((straddle_isOpen _).inter Metric.isOpen_ball) i
  rintro z ⟨hstr,hz⟩
  rw [Metric.mem_ball,dist_zero_right] at hz
  filter_upwards [straddle_eventually_of_compact_limit hlim hstr,
    hε.eventually (gt_mem_nhds (sub_pos.mpr hz)),
    hε.eventually (gt_mem_nhds (sub_pos.mpr hR))] with n hn hzn hrn havoid
  obtain ⟨q,hq,hu⟩ := straddle_connected_unit (hK n).1 hn
  obtain ⟨hqa,hqu⟩ := (hK n).2 hq
  have hp := (a n).unit_witness i z q hqu hu havoid
  have hpair := local_average_unit_pair hc hw (a n).ε_pos hu
    (by linarith [hqa.2]) (by linarith) i
  linarith

/-- The two limiting continua may be disjoint or degenerate. -/
theorem one_side_of_scales (hc : Measurable c) (hR : 3/4 < R) (hw : LocalUnit c R)
    (a : ∀ n, AtScale c (t n)) (ht : Tendsto t atTop (𝓝 0))
    (i : Fin 4) (K L : ℕ → NonemptyCompacts ℂ)
    (hK : ∀ n, (K n : Set ℂ) ⊆ annulus ∩ closure ((a n).U i))
    (hL : ∀ n, IsPreconnected (L n : Set ℂ) ∧
      (L n : Set ℂ) ⊆ annulus ∩ closure ((a n).U i))
    (A B : NonemptyCompacts ℂ) (hA : Tendsto K atTop (𝓝 A)) (hB : Tendsto L atTop (𝓝 B)) :
    OneSide (A : Set ℂ) (B : Set ℂ) := by
  have hsup : (A : Set ℂ) ⊆ spatialSupport c i :=
    support_of_witnesses volume {w | c w = i} hA ht (fun n z hz =>
      (a n).witness_measure hc i z (hK n hz).2)
  have hann := annulus_limit hA (fun n z hz => (hK n hz).1)
  have hdis := local_exclusion hc hR hw a ht hB i hL
  intro x hx y hy z hz hxy
  by_contra! hxz
  have hxD : x ∈ Metric.ball (0:ℂ) R := by
    rw [Metric.mem_ball,dist_zero_right]
    exact (hann hx).2.trans_lt hR
  exact Set.disjoint_left.mp hdis (hsup hx) ⟨⟨y,hy,z,hz,hxy,hxz⟩,hxD⟩

/-- The four-colour annulus version of forest approximation. -/
theorem forest_approximation : ForestApproximation := by
  intro c hc R hR hw hf
  let t (n : ℕ) := 1 / ((n:ℝ)+1)
  have hpos (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let a (n : ℕ) := Classical.choice (atScale_exists hc hf (hpos n))
  refine ⟨fun n => (a n).U,fun n => (a n).cover,fun n => (a n).order,
    fun n => (a n).rel_open,?_⟩
  intro i φ hφ K L hK hL A B hA hB
  exact one_side_of_scales hc hR hw (t := t ∘ φ) (fun n => a (φ n))
    (ht.comp hφ.tendsto_atTop) i K L (fun n => (hK n).2) hL A B hA hB

end Problems.DiskFive.Topology
