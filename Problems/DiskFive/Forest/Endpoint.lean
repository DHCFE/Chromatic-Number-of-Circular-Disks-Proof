import Problems.DiskFive.Forest.EndpointGeometry
import Problems.DiskFive.Palette

/-!
Choose three independent good angles. The fourth is a prescribed translate
of the last variable. We use nested almost-everywhere statements only
after fixing the preceding outer variables.
-/
noncomputable section

namespace Problems.DiskFive.Forest

open Filter MeasureTheory Topology
open Problems.DiskFive.PaletteStatement

private theorem endpoint_select {t : ℝ} {p q : ℝ → Prop}
    (hp : ∀ᶠ u in 𝓝 t, p u) (hq : ∀ᵐ u : ℝ, q u) : ∃ u, p u ∧ q u := by
  have hpos : 0 < volume {u | p u} := volume.measure_pos_of_mem_nhds hp
  exact Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne' (ae_restrict_of_ae hq)

private theorem endpoint_continuous_dir : Continuous dir :=
  continuous_subtype_val.comp Circle.exp.continuous

private theorem endpoint_vis {x : ℂ} {R t : ℝ} (h : Visible R x t) :
    ∀ᶠ u in 𝓝 t, Visible R x u := by
  have hc : Continuous (fun u => ‖x + dir u‖) :=
    (continuous_const.add endpoint_continuous_dir).norm
  exact hc.continuousAt.eventually_lt continuousAt_const h

private theorem endpoint_move {x : ℂ} {R t b : ℝ} (h : Visible R (x + dir t) b) :
    ∀ᶠ u in 𝓝 t, Visible R (x + dir u) b := by
  have hc : Continuous (fun u => ‖x + dir u + dir b‖) :=
    ((continuous_const.add endpoint_continuous_dir).add continuous_const).norm
  exact hc.continuousAt.eventually_lt continuousAt_const h

private theorem endpoint_plus {t : ℝ} {p : ℝ → Prop} (h : ∀ᶠ u in 𝓝 (t + κ), p u) :
    ∀ᶠ u in 𝓝 t, p (u + κ) := by
  have hc : ContinuousAt (fun u : ℝ => u + κ) t := continuousAt_id.add continuousAt_const
  exact hc.eventually h

private theorem endpoint_neighbor {x : ℂ} {R t : ℝ} (h : Neighbor R x t) :
    ∀ᶠ u in 𝓝 t, Neighbor R x u := by
  obtain ⟨ht, hp | hm⟩ := h
  · exact (endpoint_vis ht).and ((endpoint_plus (endpoint_vis hp)).mono fun _ hu => Or.inl hu)
  · have hc : ContinuousAt (fun u : ℝ => u - κ) t := continuousAt_id.sub continuousAt_const
    exact (endpoint_vis ht).and ((hc.eventually (endpoint_vis hm)).mono fun _ hu => Or.inr hu)

private theorem endpoint_translate {p : ℝ → Prop} (h : ∀ᵐ t : ℝ, p t) :
    ∀ᵐ t : ℝ, p (t + κ) :=
  (measurePreserving_add_right volume κ).quasiMeasurePreserving.ae h

theorem endpoint : Endpoint := by
  intro H s R h P G L x hsx hxr X Y hxy hpal
  obtain ⟨a, b, u, ha, hb, hu, hv, hab, hav, hbu⟩ := exists_endpoint_angles h hsx hxr
  obtain ⟨a', ⟨ha', hab', hav'⟩, hpa, hsa⟩ := endpoint_select
    ((endpoint_neighbor ha).and ((endpoint_move hab).and (endpoint_move hav)))
    (hpal.and (L.spare x))
  obtain ⟨b', ⟨hb', hab'', hbu'⟩, hpb, hsb, hsab⟩ := endpoint_select
    ((endpoint_neighbor hb).and ((endpoint_vis hab').and (endpoint_move hbu)))
    (hpal.and ((L.spare x).and hsa))
  obtain ⟨u', ⟨hu', hv', hbu'', hav''⟩, hpu, hpv, hsbu, hsav, hdis⟩ :=
    endpoint_select
      ((endpoint_neighbor hu).and ((endpoint_plus (endpoint_neighbor hv)).and
        ((endpoint_vis hbu').and (endpoint_plus (endpoint_vis hav')))))
      (hpal.and ((endpoint_translate hpal).and
        (hsb.and ((endpoint_translate hsa).and (L.rotate x)))))
  exact Problems.DiskFive.Palette.EndpointRule X Y hxy.1 hxy.2.1 hxy.2.2.2
    (P x a') (P x b') (P x u') (P x (u' + κ))
    (hpa ha') (hpb hb') (hpu hu') (hpv hv')
    (hsab hab'') (hsav hav'') (hsbu hbu'') hdis

end Problems.DiskFive.Forest
