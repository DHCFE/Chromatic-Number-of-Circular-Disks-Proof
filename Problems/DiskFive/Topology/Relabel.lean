import Problems.DiskFive.Topology.Statement

/-!
## Relabelling the interiors of disjoint disks

The graph-valued disk extension can introduce a vertex that was absent
on the boundary. At the level of the cover, reassign every such missing
label to a fixed label present in the closed disk. The cover stays open
relative to the annulus and its multiplicity does not increase. Closures
of the resulting sets retain witnesses even in a shrinking disk.
-/

open Set Filter Topology TopologicalSpace
open Problems.DiskFive.CoverStatement

namespace Problems.DiskFive.Topology

/-- The sets `P i` are closed witnesses for the labels before extension.
`O d` and `D d` are the open and closed disks. -/
theorem relabel_disks {ι : Type} [Finite ι] (P : Fin 4 → Set ℂ)
    (hP : ∀ i, IsClosed (P i)) (D O : ι → Set ℂ)
    (hD : ∀ d, IsClosed (D d)) (hO : ∀ d, IsOpen (O d))
    (hOD : ∀ d, O d ⊆ D d)
    (hdis : ∀ d e z, z ∈ D d → z ∈ D e → d = e)
    (hact : ∀ d, ∃ i, (D d ∩ P i).Nonempty)
    (V : Fin 4 → Set ℂ)
    (hV : LocallyCovered V) (hord : OrderTwo V)
    (hop : ∀ j z, z ∈ annulus → z ∈ V j → V j ∈ 𝓝[annulus] z)
    (hw : ∀ j z, z ∈ V j → z ∈ P j ∨ ∃ d, z ∈ O d) :
    ∃ U : Fin 4 → Set ℂ, LocallyCovered U ∧ OrderTwo U ∧
      (∀ i z, z ∈ annulus → z ∈ U i → U i ∈ 𝓝[annulus] z) ∧
      ∀ i z, z ∈ closure (U i) →
        z ∈ P i ∨ ∃ d, z ∈ D d ∧ (D d ∩ P i).Nonempty := by
  classical
  let B (d : ι) (j : Fin 4) := (D d ∩ P j).Nonempty
  choose b hb using hact
  let R (z : ℂ) (j i : Fin 4) :=
    (j = i ∧ ∀ d, z ∈ D d → B d j) ∨ (∃ d, z ∈ O d ∧ ¬ B d j ∧ b d = i)
  have htotal (z : ℂ) (j : Fin 4) (hj : z ∈ V j) : ∃ i, R z j i := by
    by_cases hj' : ∀ d, z ∈ D d → B d j
    · exact ⟨j,Or.inl ⟨rfl,hj'⟩⟩
    push Not at hj'
    obtain ⟨d,hzd,hd⟩ := hj'
    rcases hw j z hj with h | ⟨e,hze⟩
    · exact False.elim (hd ⟨z,hzd,h⟩)
    · obtain rfl := hdis d e z hzd (hOD e hze)
      exact ⟨b d,Or.inr ⟨d,hze,hd,rfl⟩⟩
  have hunique (z : ℂ) (j i k : Fin 4) (hi : R z j i) (hk : R z j k) : i = k := by
    rcases hi with ⟨rfl,hi⟩ | ⟨d,hzd,hd,rfl⟩ <;>
      rcases hk with ⟨rfl,hk⟩ | ⟨e,hze,he,rfl⟩
    · rfl
    · exact False.elim (he (hi e (hOD e hze)))
    · exact False.elim (hd (hk d (hOD d hzd)))
    · rw [hdis d e z (hOD d hzd) (hOD e hze)]
  have hR (z : ℂ) (j i : Fin 4) (h : R z j i) : ∀ᶠ y in 𝓝 z, R y j i := by
    rcases h with ⟨rfl,h⟩ | ⟨d,hzd,hd,rfl⟩
    · have ht : ∀ᶠ y in 𝓝 z, ∀ d, y ∈ D d → B d j := by
        apply Filter.eventually_all.mpr
        intro d
        by_cases hd : B d j
        · exact Eventually.of_forall (fun _ _ => hd)
        · filter_upwards [(hD d).isOpen_compl.mem_nhds (x := z) (fun h' => hd (h d h'))]
            with y hy h'
          exact False.elim (hy h')
      exact ht.mono (fun _ hy => Or.inl ⟨rfl,hy⟩)
    · filter_upwards [(hO d).mem_nhds hzd] with y hy
      exact Or.inr ⟨d,hy,hd,rfl⟩
  let U (i : Fin 4) := {z : ℂ | ∃ j, z ∈ V j ∧ R z j i}
  have hU (i : Fin 4) (z : ℂ) (hz : z ∈ annulus) (hi : z ∈ U i) :
      U i ∈ 𝓝[annulus] z := by
    obtain ⟨j,hj,h⟩ := hi
    filter_upwards [hop j z hz hj,(hR z j i h).filter_mono nhdsWithin_le_nhds] with y hy hy'
    exact ⟨j,hy,hy'⟩
  refine ⟨U,?_,?_,hU,?_⟩
  · intro z hz
    obtain ⟨j,hj⟩ := hV z hz
    have hj' := mem_of_mem_nhdsWithin hz hj
    obtain ⟨i,hi⟩ := htotal z j hj'
    exact ⟨i,hU i z hz ⟨j,hj',hi⟩⟩
  · rintro z hz i j k ⟨a,ha,hai⟩ ⟨b,hb,hbj⟩ ⟨c,hc,hck⟩
    rcases hord z hz a b c ha hb hc with rfl | rfl | rfl
    · exact Or.inl (hunique _ _ _ _ hai hbj)
    · exact Or.inr (Or.inl (hunique _ _ _ _ hbj hck))
    · exact Or.inr (Or.inr (hunique _ _ _ _ hai hck))
  · intro i
    let F := P i ∪ ⋃ d : {d // B d i}, D d.val
    have hF : IsClosed F := (hP i).union (isClosed_iUnion_of_finite (fun d => hD d.val))
    have hs : U i ⊆ F := by
      rintro z ⟨j,hj,⟨rfl,h⟩ | ⟨d,hzd,_,rfl⟩⟩
      · rcases hw j z hj with h' | ⟨d,hzd⟩
        · exact Or.inl h'
        · have hzd' := hOD d hzd
          exact Or.inr (mem_iUnion.mpr ⟨⟨d,h d hzd'⟩,hzd'⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨d,hb d⟩,hOD d hzd⟩)
    intro z hz
    rcases closure_minimal hs hF hz with h | h
    · exact Or.inl h
    · obtain ⟨d,hd⟩ := mem_iUnion.mp h
      exact Or.inr ⟨d.val,hd,d.property⟩



/-- Positive coordinates of a continuous graph map give the initial cover.
This formulation is independent of the chosen graph realization. -/
theorem coordinates_cover (f : ↥annulus → Fin 4 → ℝ) (hf : Continuous f)
    (hpos : ∀ z, ∃ i, 0 < f z i)
    (htwo : ∀ z, ∃ a b, ∀ i, 0 < f z i → i = a ∨ i = b) :
    ∃ V : Fin 4 → Set ℂ, LocallyCovered V ∧ OrderTwo V ∧
      (∀ i z, z ∈ annulus → z ∈ V i → V i ∈ 𝓝[annulus] z) ∧
      ∀ i z, z ∈ V i → ∃ hz : z ∈ annulus, 0 < f ⟨z,hz⟩ i := by
  let V (i : Fin 4) := {z : ℂ | ∃ hz : z ∈ annulus, 0 < f ⟨z,hz⟩ i}
  have hop (i : Fin 4) (z : ℂ) (hz : z ∈ annulus) (h : z ∈ V i) :
      V i ∈ 𝓝[annulus] z := by
    obtain ⟨_,hi⟩ := h
    have ht := ((continuous_apply i).comp hf).continuousAt (x := ⟨z,hz⟩)
    rw [nhdsWithin_eq_map_subtype_coe hz,Filter.mem_map]
    apply Filter.mem_of_superset (ht.preimage_mem_nhds (lt_mem_nhds hi))
    exact fun y hy => ⟨y.property,hy⟩
  refine ⟨V,?_,?_,hop,fun _ _ h => h⟩
  · intro z hz
    obtain ⟨i,hi⟩ := hpos ⟨z,hz⟩
    exact ⟨i,hop i z hz ⟨hz,hi⟩⟩
  · rintro z hz i j k ⟨_,hi⟩ ⟨_,hj⟩ ⟨_,hk⟩
    obtain ⟨a,b,h⟩ := htwo ⟨z,hz⟩
    rcases h i hi with rfl|rfl <;> rcases h j hj with rfl|rfl <;>
      rcases h k hk with rfl|rfl <;> simp

end Problems.DiskFive.Topology
