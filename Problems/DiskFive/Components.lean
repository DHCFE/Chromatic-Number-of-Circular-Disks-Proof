import Problems.DiskFive.Limits
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected

/-!
Split each color into relative connected components and give a common label
to those meeting the inner circle. The local connected neighborhood is
constructed directly by retracting a small ball radially onto the annulus.
-/
open Set Filter Topology TopologicalSpace
open Problems.DiskFive.CoverStatement Problems.DiskFive.LimitStatement

namespace Problems.DiskFive.Components

private noncomputable def retract (z : ℂ) : ℂ :=
  (max (49/100) (min (3/4) ‖z‖) / ‖z‖) • z

private theorem fix {z : ℂ} (hz : z ∈ annulus) : retract z = z := by
  have hp : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hz.1
  rw [retract, min_eq_right hz.2, max_eq_right hz.1,div_self hp.ne',one_smul]

private theorem retract_mem {z : ℂ} (hz : z ≠ 0) : retract z ∈ annulus := by
  have hp := norm_pos_iff.mpr hz
  have hj : 0 ≤ max (49/100) (min (3/4) ‖z‖) := le_max_of_le_left (by norm_num)
  change 49/100 ≤ ‖retract z‖ ∧ ‖retract z‖ ≤ 3/4
  rw [retract,norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hj hp.le),
    div_mul_cancel₀ _ hp.ne']
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

private theorem retract_continuous {z : ℂ} (hz : z ≠ 0) : ContinuousAt retract z :=
  ((continuous_const.max (continuous_const.min continuous_norm)).continuousAt.div
    continuous_norm.continuousAt (norm_ne_zero_iff.mpr hz)).smul continuousAt_id

/-- A component containing a relative neighborhood's center itself contains
a relative neighborhood. This includes both boundary circles. -/
theorem component_nhds {x : ℂ} {V : Set ℂ} (hx : x ∈ annulus) (hv : V ∈ 𝓝[annulus] x) :
    connectedComponentIn (annulus ∩ V) x ∈ 𝓝[annulus] x := by
  obtain ⟨u,hu,huv⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hv
  have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hx.1)
  have hr : retract ⁻¹' u ∈ 𝓝 x := (retract_continuous hx0).preimage_mem_nhds (by rwa [fix hx])
  obtain ⟨ε,he,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (isOpen_ne.mem_nhds hx0) hr)
  have hc : ContinuousOn retract (Metric.ball x ε) :=
    fun _ hz => (retract_continuous (hb hz).1).continuousWithinAt
  have hcon := (convex_ball x ε).isPreconnected.image retract hc
  have hmem : x ∈ retract '' Metric.ball x ε :=
    ⟨x,Metric.mem_ball_self he,fix hx⟩
  have hsub : retract '' Metric.ball x ε ⊆ annulus ∩ V := by
    rintro _ ⟨z,hz,rfl⟩
    have hz' := retract_mem (hb hz).1
    exact ⟨hz',huv ⟨(hb hz).2,hz'⟩⟩
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨_, Metric.ball_mem_nhds x he, fun z hz => ?_⟩
  exact hcon.subset_connectedComponentIn hmem hsub ⟨z,hz.1,fix hz.2⟩

private def meets (C : Set ℂ) : Prop := ∃ x ∈ C, ‖x‖ = 49/100

private noncomputable def label (C : Set ℂ) : Option (Set ℂ) := by
  classical
  exact if meets C then none else some C

private theorem close_pair {C D : Set ℂ} {x : ℂ} (hx : x ∈ C) (h : label C = label D) :
    ∃ a ∈ C, ∃ b ∈ D, dist a b ≤ 49/50 := by
  classical
  by_cases hc : meets C
  · by_cases hd : meets D
    · obtain ⟨a,ha,ha'⟩ := hc
      obtain ⟨b,hb,hb'⟩ := hd
      refine ⟨a,ha,b,hb,?_⟩
      rw [dist_eq_norm]
      linarith only [ha',hb',norm_sub_le a b]
    · simp [label,hc,hd] at h
  · by_cases hd : meets D
    · simp [label,hc,hd] at h
    · have he : C = D := by simpa [label,hc,hd] using h
      subst D
      exact ⟨x,hx,x,hx,by norm_num⟩

private theorem closure_sub {V C : Set ℂ} (h : C ⊆ annulus ∩ V) :
    closure C ⊆ annulus ∩ closure V :=
  subset_inter (closure_minimal (h.trans inter_subset_left) Cover.compact_annulus.isClosed)
    (closure_mono (h.trans inter_subset_right))

private theorem small {V : Set ℂ} {d : ℝ} (hb : Bound V d) {C D : Set ℂ}
    (hc : IsPreconnected C) (hd : IsPreconnected D) (hc' : C ⊆ annulus ∩ V)
    (hd' : D ⊆ annulus ∩ V) {x y : ℂ} (hx : x ∈ C) (hy : y ∈ D)
    (he : label C = label D) : dist x y ≤ d := by
  have h1 := closure_sub hc'
  have h2 := closure_sub hd'
  have hkc := Cover.compact_annulus.of_isClosed_subset isClosed_closure
    (h1.trans inter_subset_left)
  have hkd := Cover.compact_annulus.of_isClosed_subset isClosed_closure
    (h2.trans inter_subset_left)
  let K : NonemptyCompacts ℂ := ⟨⟨closure C,hkc⟩, x,subset_closure hx⟩
  let L : NonemptyCompacts ℂ := ⟨⟨closure D,hkd⟩, y,subset_closure hy⟩
  obtain ⟨a,ha,b,hb',hab⟩ := close_pair hx he
  exact hb K L hc.closure h1 hd.closure h2
    ⟨a,subset_closure ha,b,subset_closure hb',hab⟩
    x (subset_closure hx) y (subset_closure hy)

private abbrev Index := Fin 4 × Option (Set ℂ)

private def refineCover (U : Fin 4 → Set ℂ) (p : Index) : Set ℂ :=
  {z | z ∈ annulus ∩ U p.1 ∧ label (connectedComponentIn (annulus ∩ U p.1) z) = p.2}

private theorem local_refinement {U : Fin 4 → Set ℂ} (h : LocallyCovered U) :
    LocallyCovered (refineCover U) := by
  intro x hx
  obtain ⟨i,hi⟩ := h x hx
  refine ⟨(i,label (connectedComponentIn (annulus ∩ U i) x)), ?_⟩
  apply mem_of_superset (component_nhds hx hi)
  intro z hz
  exact ⟨connectedComponentIn_subset _ _ hz,congrArg label (connectedComponentIn_eq hz).symm⟩

private theorem order_refinement {U : Fin 4 → Set ℂ} (h : OrderTwo U) :
    OrderTwo (refineCover U) := by
  intro z hz i j k hi hj hk
  have inj : ∀ p q, z ∈ refineCover U p → z ∈ refineCover U q → p.1 = q.1 → p = q := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ha hc he
    change a = c at he
    subst c
    exact Prod.ext rfl (ha.2.symm.trans hc.2)
  rcases h z hz i.1 j.1 k.1 hi.1.2 hj.1.2 hk.1.2 with he|he|he
  · exact Or.inl (inj _ _ hi hj he)
  · exact Or.inr (Or.inl (inj _ _ hj hk he))
  · exact Or.inr (Or.inr (inj _ _ hi hk he))

private theorem inner_refinement (U : Fin 4 → Set ℂ) : InnerFour (refineCover U) := by
  refine ⟨fun i => (i,none),?_⟩
  intro z hz i hi
  have h : meets (connectedComponentIn (annulus ∩ U i.1) z) :=
    ⟨z,mem_connectedComponentIn hi.1,hz⟩
  exact ⟨i.1,Prod.ext rfl (hi.2.symm.trans (by simp [label,h]))⟩

theorem MergedObstruction : LimitStatement.MergedObstruction := by
  intro U hl ho _ hb
  apply Cover.Cover21 Index (refineCover U) (local_refinement hl)
    (order_refinement ho) (inner_refinement U)
  intro i x _ hx y _ hy
  exact small (hb i.1) isPreconnected_connectedComponentIn isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ x) (connectedComponentIn_subset _ y)
    (mem_connectedComponentIn hx.1) (mem_connectedComponentIn hy.1) (hx.2.trans hy.2.symm)

theorem NoLimitCovers : LimitStatement.NoLimitCovers := by
  rintro ⟨U,hl,ho,hu,h⟩
  have hb : ∀ᶠ n in atTop, ∀ i, Bound (U n i) (21/20) :=
    eventually_all.mpr fun i => Limits.HausdorffBound U i (h i) _ (by norm_num)
  obtain ⟨n,hn⟩ := hb.exists
  exact MergedObstruction (U n) (hl n) (ho n) (hu n) hn

end Problems.DiskFive.Components
