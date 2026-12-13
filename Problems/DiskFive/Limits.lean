import Problems.DiskFive.LimitStatement
import Problems.DiskFive.Cover

/-!
The Hausdorff topology on nonempty compact subsets is the Vietoris topology.
Connectedness and the existence of a short and a long cross-pair pass to a
common subsequential limit. No parametrization of paths is necessary.
-/
open Set Filter Topology TopologicalSpace
open Problems.DiskFive.CoverStatement Problems.DiskFive.LimitStatement

namespace Problems.DiskFive.Limits

/-- Hausdorff limits of nonempty compact connected sets stay connected. -/
theorem preconnected_limit {K : ℕ → NonemptyCompacts ℂ} {A : NonemptyCompacts ℂ}
    (hk : ∀ n, IsPreconnected (K n : Set ℂ)) (ht : Tendsto K atTop (𝓝 A)) :
    IsPreconnected (A : Set ℂ) := by
  rintro u v hu hv hc ⟨x,hx,hxu⟩ ⟨y,hy,hyv⟩
  by_contra hn
  have ha := A.isCompact.isClosed
  have hd : Disjoint ((A : Set ℂ) \ v) ((A : Set ℂ) \ u) := by
    apply disjoint_left.mpr
    intro z hz hz'
    exact (hc hz.1).elim hz'.2 hz.2
  obtain ⟨s,t,hs,hτ,h1,h2,hst⟩ := normal_separation (ha.sdiff hv) (ha.sdiff hu) hd
  have hsub : (A : Set ℂ) ⊆ s ∪ t := by
    intro z hz
    by_cases hzv : z ∈ v
    · exact Or.inr (h2 ⟨hz,fun hzu => hn ⟨z,hz,hzu,hzv⟩⟩)
    · exact Or.inl (h1 ⟨hz,hzv⟩)
  have hs' : ((A : Set ℂ) ∩ s).Nonempty :=
    ⟨x,hx,h1 ⟨hx,fun hxv => hn ⟨x,hx,hxu,hxv⟩⟩⟩
  have ht' : ((A : Set ℂ) ∩ t).Nonempty :=
    ⟨y,hy,h2 ⟨hy,fun hyu => hn ⟨y,hy,hyu,hyv⟩⟩⟩
  have e1 := ht.eventually
    ((NonemptyCompacts.isOpen_subsets_of_isOpen (hs.union hτ)).mem_nhds hsub)
  have e2 := ht.eventually ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hs).mem_nhds hs')
  have e3 := ht.eventually ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hτ).mem_nhds ht')
  obtain ⟨n,hn1,hn2,hn3⟩ := (e1.and (e2.and e3)).exists
  obtain ⟨_,_,hz,hz'⟩ := hk n s t hs hτ hn1 hn2 hn3
  exact disjoint_left.mp hst hz hz'

private theorem cross_limit {K L : ℕ → NonemptyCompacts ℂ} {A B : NonemptyCompacts ℂ}
    (hk : Tendsto K atTop (𝓝 A)) (hl : Tendsto L atTop (𝓝 B))
    {F : Set (ℂ × ℂ)} (hf : IsClosed F)
    (h : ∀ n, ∃ x ∈ (K n : Set ℂ), ∃ y ∈ (L n : Set ℂ), (x,y) ∈ F) :
    ∃ x ∈ (A : Set ℂ), ∃ y ∈ (B : Set ℂ), (x,y) ∈ F := by
  have hp : Tendsto (fun n => K n ×ˢ L n) atTop (𝓝 (A ×ˢ B)) :=
    NonemptyCompacts.continuous_prod.continuousAt.tendsto.comp (hk.prodMk_nhds hl)
  have hm : ∀ᶠ n in atTop, ((↑(K n ×ˢ L n) : Set (ℂ × ℂ)) ∩ F).Nonempty := by
    apply Eventually.of_forall
    intro n
    obtain ⟨x,hx,y,hy,hxy⟩ := h n
    exact ⟨(x,y),⟨hx,hy⟩,hxy⟩
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hxy⟩ :=
    (NonemptyCompacts.isClosed_inter_nonempty_of_isClosed hf).mem_of_tendsto hp hm
  exact ⟨x,hx,y,hy,hxy⟩

private def Both (K L : NonemptyCompacts ℂ) (d : ℝ) : Prop :=
  (∃ x ∈ (K : Set ℂ), ∃ y ∈ (L : Set ℂ), dist x y ≤ 49/50) ∧
  (∃ x ∈ (K : Set ℂ), ∃ y ∈ (L : Set ℂ), d ≤ dist x y)

private theorem both_limit {K L : ℕ → NonemptyCompacts ℂ} {A B : NonemptyCompacts ℂ}
    {d : ℝ} (hk : Tendsto K atTop (𝓝 A)) (hl : Tendsto L atTop (𝓝 B))
    (h : ∀ n, Both (K n) (L n) d) : Both A B d :=
  ⟨cross_limit hk hl (F := {p | dist p.1 p.2 ≤ 49/50})
      (isClosed_le (continuous_fst.dist continuous_snd) continuous_const) (fun n => (h n).1),
    cross_limit hk hl (F := {p | d ≤ dist p.1 p.2})
      (isClosed_le continuous_const (continuous_fst.dist continuous_snd)) (fun n => (h n).2)⟩

private theorem violation {V : Set ℂ} {d : ℝ} (h : ¬ Bound V d) :
    ∃ K L : NonemptyCompacts ℂ,
      (IsPreconnected (K : Set ℂ) ∧ (K : Set ℂ) ⊆ annulus ∩ closure V) ∧
      (IsPreconnected (L : Set ℂ) ∧ (L : Set ℂ) ⊆ annulus ∩ closure V) ∧ Both K L d := by
  unfold Bound at h
  push Not at h
  obtain ⟨K,L,hk,hs,hl,ht,hb,x,hx,y,hy,hd⟩ := h
  exact ⟨K,L,⟨hk,hs⟩,⟨hl,ht⟩,hb,x,hx,y,hy,hd.le⟩

theorem HausdorffBound : LimitStatement.HausdorffBound := by
  intro U i hside d hd
  by_contra h
  obtain ⟨φ,hφ,hbad⟩ := Nat.exists_strictMono_subsequence
    (frequently_atTop'.mp (not_eventually.mp h))
  choose K L hkl using fun n => violation (hbad n)
  have hc := NonemptyCompacts.isCompact_subsets_of_isCompact Cover.compact_annulus
  obtain ⟨⟨A,B⟩,_,ψ,hψ,ht⟩ := (hc.prod hc).tendsto_subseq
    (x := fun n => (K n,L n)) (fun n =>
      ⟨((hkl n).1.2.trans inter_subset_left), ((hkl n).2.1.2.trans inter_subset_left)⟩)
  have hk : Tendsto (K ∘ ψ) atTop (𝓝 A) := (continuous_fst.tendsto _).comp ht
  have hl : Tendsto (L ∘ ψ) atTop (𝓝 B) := (continuous_snd.tendsto _).comp ht
  have hk' : Topology.Traces U i (φ ∘ ψ) (K ∘ ψ) := fun n => (hkl (ψ n)).1
  have hl' : Topology.Traces U i (φ ∘ ψ) (L ∘ ψ) := fun n => (hkl (ψ n)).2.1
  have hab := hside _ (hφ.comp hψ) _ _ hk' hl' A B hk hl
  have hba := hside _ (hφ.comp hψ) _ _ hl' hk' B A hl hk
  have ha := preconnected_limit (fun n => (hk' n).1) hk
  have hb := preconnected_limit (fun n => (hl' n).1) hl
  obtain ⟨⟨a,hs,b,hs',hsb⟩,x,hx,y,hy,hxy⟩ := both_limit (d:=d) hk hl
    (fun n => (hkl (ψ n)).2.2)
  have hshort : dist a b < 1 := lt_of_le_of_lt hsb (by norm_num)
  have hle := Cover.ComplexMerge _ _ ha hb hab hba ⟨a,hs,b,hs',hshort⟩ x hx y hy
  exact hd.not_ge (hxy.trans hle)

end Problems.DiskFive.Limits
