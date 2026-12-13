/- The last integral estimate specializes openai/math at
   0a7d702ba75db81ba09de7600adeefcd637588c1,
   lean/OAI/Geometry/PlaneColoring/DiskAverages.lean (Apache-2.0).
   The unit-distance bound is needed only inside a specified open disk. -/
import Problems.DiskFive.Topology.ForestStatement
import Problems.DiskFive.OAI.Geometry.PlaneColoring.DiskAverages

open scoped Classical
open Set Filter Topology MeasureTheory
open OAI.EuclideanFiveColor

namespace Problems.DiskFive.Topology

lemma local_translated_pair {c : ℂ → Fin 4} {R : ℝ} (hw : LocalUnit c R)
    {q z : ℂ} (hu : dist z q = 1) :
    ∀ᵐ v ∂(volume : Measure ℂ),
      q + v ∈ Metric.ball (0:ℂ) R → z + v ∈ Metric.ball (0:ℂ) R → c (q+v) ≠ c (z+v) := by
  have h := (measurePreserving_add_left (volume : Measure ℂ) q).quasiMeasurePreserving.ae
    (hw (z-q) (by rwa [← dist_eq_norm]))
  filter_upwards [h] with v hv
  change q + v ∈ Metric.ball (0:ℂ) R → (q + v) + (z-q) ∈ Metric.ball (0:ℂ) R →
    c (q+v) ≠ c ((q+v)+(z-q)) at hv
  rwa [show q+v+(z-q) = z+v by ring] at hv

lemma local_average_unit_pair {c : ℂ → Fin 4} (hc : Measurable c)
    {R : ℝ} (hw : LocalUnit c R) {ε : ℝ} (hε : 0 < ε)
    {q z : ℂ} (hu : dist z q = 1) (hq : ‖q‖ + ε < R) (hz : ‖z‖ + ε < R)
    (i : Fin 4) : diskAverage c ε i q + diskAverage c ε i z ≤ 1 := by
  have hbound : ∀ᵐ v ∂diskLaw ε, colorFn c i (q+v) + colorFn c i (z+v) ≤ 1 := by
    filter_upwards [diskLaw_mem_ball hε,
      (diskLaw_absolutelyContinuous ε).ae_le (local_translated_pair hw hu)] with v hv hv'
    rw [Metric.mem_ball,dist_zero_right] at hv
    have hq' : q+v ∈ Metric.ball (0:ℂ) R := by
      rw [Metric.mem_ball,dist_zero_right]
      linarith [norm_add_le q v]
    have hz' : z+v ∈ Metric.ball (0:ℂ) R := by
      rw [Metric.mem_ball,dist_zero_right]
      linarith [norm_add_le z v]
    have hne := hv' hq' hz'
    simp only [colorFn]
    split_ifs with h1 h2 h2 <;> try norm_num
    exact False.elim (hne (h1.trans h2.symm))
  have := diskLaw_probability hε
  rw [diskAverage,diskAverage,
    ← integral_add (colorFn_integrable (μ := diskLaw ε) hc i q)
      (colorFn_integrable (μ := diskLaw ε) hc i z)]
  simpa using integral_mono_ae ((colorFn_integrable (μ := diskLaw ε) hc i q).add
    (colorFn_integrable (μ := diskLaw ε) hc i z)) (integrable_const (1:ℝ)) hbound

end Problems.DiskFive.Topology
