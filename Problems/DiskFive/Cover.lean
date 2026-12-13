import Problems.DiskFive.PolarGrid
import Problems.DiskFive.Merge
import Problems.DiskFive.Outer
import Mathlib.Data.Nat.Pairing

/-!
Short labels cannot cover the annulus with multiplicity two and at most four
labels meeting its inner circle. We use the Lebesgue number to move either
endpoint of an equal-label pair by one mesh step. Thus the pointwise strict
quarter-turn bound suffices without a uniform diameter gap.
-/
namespace Problems.DiskFive.Cover

open Set Topology CoverStatement AnnulusStatement BandStatement Statement

private noncomputable def xy (z : ℂ) : Point := (z.re, z.im)

private theorem distance (p q : ℂ) : sqDist (xy p) (xy q) = (dist p q)^2 := by
  simp only [xy, sqDist, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im]
  ring

private theorem oneside {K L : Set ℂ} (h : OneSide K L) :
    MergeStatement.OneSide (xy '' K) (xy '' L) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ hd
  rw [distance] at hd ⊢
  have ht : dist a u < 1 := by nlinarith only [hd]
  nlinarith only [h a ha u hu v hv ht, dist_nonneg (x:=a) (y:=v)]

theorem ComplexMerge : CoverStatement.ComplexMerge := by
  rintro K L hk hl hkl hlk ⟨a,ha,u,hu,hau⟩ b hb v hv
  have hc : Continuous xy := Complex.continuous_re.prodMk Complex.continuous_im
  have hshort : sqDist (xy a) (xy u) < 1 := by
    rw [distance]
    nlinarith only [hau, dist_nonneg (x:=a) (y:=u)]
  have h := Merge.MergeBound _ _ (hk.image xy hc.continuousOn) (hl.image xy hc.continuousOn)
    (oneside hkl) (oneside hlk)
    ⟨_,mem_image_of_mem _ ha, _, mem_image_of_mem _ hu,hshort⟩
    _ (mem_image_of_mem _ hb) _ (mem_image_of_mem _ hv)
  rw [distance] at h
  nlinarith only [h]

theorem compact_annulus : IsCompact annulus := by
  apply (isCompact_closedBall (0:ℂ) (3/4)).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.2

private theorem assign {I : Type} {V : I → Set ℂ} (d : I) (hloc : LocallyCovered V) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ p : ℂ → I,
      ∀ x ∈ annulus, ∀ y ∈ annulus, dist x y < δ → y ∈ V (p x) := by
  choose idx hidx using hloc
  obtain ⟨δ,hd,H⟩ := Metric.uniformity_basis_dist.lebesgue_number_lemma_nhdsWithin'
    (U := fun x hx => V (idx x hx)) compact_annulus hidx
  have h : ∀ x, ∃ i, x ∈ annulus → ∀ y ∈ annulus, dist x y < δ → y ∈ V i := by
    intro x
    by_cases hx : x ∈ annulus
    · obtain ⟨w,hw⟩ := H x hx
      exact ⟨idx w w.property,fun _ _ hy hxy => hw ⟨hxy,hy⟩⟩
    · exact ⟨d,fun h => (hx h).elim⟩
  choose p hp using h
  exact ⟨δ,hd,p,hp⟩

/-- Move the two endpoints by at most one column to reach the forbidden
middle half of the circle. The last column is a copy of column zero. -/
private theorem adjust {n i j : ℕ} (hn : 2 ≤ n) (hi : i ≤ j) (hj : j ≤ 4*n)
    (h : ¬(j + 2 ≤ i+n ∨ i+3*n+2 ≤ j)) :
    ∃ a b, a ≤ 4*n ∧ b ≤ 4*n ∧ i ≤ a+1 ∧ a ≤ i+1 ∧ j ≤ b+1 ∧ b ≤ j+1 ∧
      a+n ≤ b ∧ b ≤ a+3*n := by
  by_cases h1 : i+n ≤ j
  · by_cases h2 : j ≤ i+3*n
    · exact ⟨i,j,by omega⟩
    · exact ⟨i,j-1,by omega⟩
  · by_cases h2 : i = 0
    · exact ⟨i,j+1,by omega⟩
    · exact ⟨i-1,j,by omega⟩

theorem CoverObstruction : CoverStatement.CoverObstruction := by
  rintro I V hloc ho ⟨inner,hi⟩ hshort
  obtain ⟨δ,hd,p,hp⟩ := assign (inner 0) hloc
  obtain ⟨n,hn,Z,hg⟩ := PolarGrid.exists_grid hd
  let row := fun m : ℕ => p (Z (Nat.pairEquiv.symm m).1 (Nat.pairEquiv.symm m).2)
  let code := Function.invFun row
  let L := fun r j => code (p (Z r j))
  have hdec : ∀ r j, row (L r j) = p (Z r j) := by
    intro r j
    exact Function.invFun_eq ⟨Nat.pairEquiv (r,j), by simp only [row,Equiv.symm_apply_apply]⟩
  have near : ∀ r s i j, r ≤ n → s ≤ n → i ≤ 4*n → j ≤ 4*n →
      r ≤ s+1 → s ≤ r+1 → i ≤ j+1 → j ≤ i+1 → Z s j ∈ V (p (Z r i)) :=
    fun r s i j hr hs h1 h2 a b c d => hp _ (hg.mem r hr i h1) _ (hg.mem s hs j h2)
      (hg.near r s i j hr hs h1 h2 a b c d)
  apply Outer.OuterObstruction n n L hn
  · constructor
    · intro r _
      simp only [L,hg.seam]
    · intro r hr j hj
      have htwo : ∀ a b c, Z r j ∈ V a → Z r j ∈ V b → Z r j ∈ V c →
          Few (code a) (code b) (code c) := by
        intro a b c ha hb hc
        rcases ho _ (hg.mem r hr.le j hj.le) a b c ha hb hc with h|h|h
        · exact Or.inl (congrArg code h)
        · exact Or.inr (Or.inl (congrArg code h))
        · exact Or.inr (Or.inr (congrArg code h))
      constructor <;> apply htwo <;> apply near <;> omega
  · refine ⟨fun a => code (inner a), ?_⟩
    intro j hj
    obtain ⟨a,ha⟩ := hi _ (hg.inner j) _ (near 0 0 j j (by omega) (by omega) hj hj
      (by omega) (by omega) (by omega) (by omega))
    exact ⟨a,congrArg code ha⟩
  · intro i j hij hj h
    have he : p (Z n i) = p (Z n j) := by rw [← hdec, ← hdec n j, h]
    by_contra hbad
    obtain ⟨a,b,ha,hb,h1,h2,h3,h4,h5,h6⟩ := adjust hn hij hj hbad
    have hpa := near n n i a le_rfl le_rfl (hij.trans hj) ha (by omega) (by omega) h1 h2
    have hpb := near n n j b le_rfl le_rfl hj hb (by omega) (by omega) h3 h4
    rw [he] at hpa
    exact (hg.far a b h5 h6).not_gt
      (hshort _ _ (hg.mem n le_rfl a ha) hpa _ (hg.mem n le_rfl b hb) hpb)

theorem Cover21 : CoverStatement.Cover21 := by
  intro I V hloc ho hi hs
  apply CoverObstruction I V hloc ho hi
  intro i x hx hx' y hy hy'
  nlinarith only [hs i x hx hx' y hy hy', dist_nonneg (x:=x) (y:=y)]

end Problems.DiskFive.Cover
