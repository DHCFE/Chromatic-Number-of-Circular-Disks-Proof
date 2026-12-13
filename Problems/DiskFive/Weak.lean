import Problems.DiskFive.EdgeMotion
import Problems.DiskFive.Critical
import Problems.DiskFive.Components
import Problems.DiskFive.Extension.Solution
import Problems.DiskFive.Forest.Bridge
import Problems.DiskFive.Forest.Endpoint
import Problems.DiskFive.Forest.Forest
import Problems.DiskFive.Topology.Approximation

/-!
The measurable upper bound uses circle sampling, the forest theorem and
annular topology. It is independent of transfer from arbitrary colorings.
-/
namespace Problems.DiskFive.Weak

open MeasureTheory OAI.EuclideanFiveColor
open CriticalStatement Transfer.Statement WeakStatement

theorem WeakNoFour : WeakStatement.WeakNoFour := by
  intro R hR d hd
  obtain ⟨r,hr,hhi⟩ := exists_between (lt_min hR Critical.critical_data.2.1)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hhi
  have hr0 : 3/4 < r := Critical.critical_data.1.trans hr
  have hsub := Metric.ball_subset_ball (x := (0:ℂ)) h1.le
  have hw : WeakOnDisk r d := by
    refine ⟨hd.1,?_⟩
    filter_upwards [hd.2] with p hp
    exact fun hx hy => hp (hsub hx) (hsub hy)
  obtain ⟨H,s,hp⟩ := Critical.parameters hr h2
  obtain ⟨hu,P,hP⟩ := Forest.sampling_bridge r d hw (Extension.ExtendWeak r d hw)
  apply Components.NoLimitCovers
  apply Topology.forest_approximation d hd.1 r hr0 hu
  intro x hx
  have hx' : ‖x‖ < r := lt_of_le_of_lt hx.2 hr0
  have hg := Forest.forest_of_endpoint Forest.endpoint H s r hp P _ hP x hx
  simpa only [Forest.diskGraph,if_pos hx'] using hg

theorem PositiveMass : WeakStatement.PositiveMass := by
  intro R hR d hd
  by_contra! hz
  have hn : ∀ᵐ p ∂edgeMeasure, p ∉ Bad R d := ae_iff.mpr (by
    simpa only [not_not,Set.ofPred_mem_eq] using nonpos_iff_eq_zero.mp hz)
  let c := hd.mk d
  have hbase : ∀ᵐ p ∂edgeMeasure, d p.1 = c p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hd.ae_eq_mk
  have hend := (EdgeMotion.preserving 1 0).quasiMeasurePreserving.ae hbase
  apply WeakNoFour R hR c
  refine ⟨hd.measurable_mk,?_⟩
  filter_upwards [hn,hbase,hend] with p hp hb he
  simp only [EdgeMotion.place,mul_one] at he
  intro hx hy heq
  exact hp ⟨hx,hy,hb.trans (heq.trans he.symm)⟩

end Problems.DiskFive.Weak
