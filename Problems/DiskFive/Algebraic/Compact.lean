import Problems.DiskFive.Algebraic.Statement
import Problems.DiskFive.Transfer.AlgebraicStatement

/-!
Apply compactness on the space of all assignments to the algebraic plane.
Of the finite obstructions choose an inclusion-minimal one, testing every
induced unit edge. Its one-vertex deletions admit four colours, so a single
additional colour suffices to restore the vertex.
-/
namespace Problems.DiskFive.Algebraic

noncomputable section
open scoped Classical
open Problems.DiskFive.Statement OAI.PlaneFiveColor.Spectral

private def Forbidden (V : Finset E) : Prop :=
  ∀ c : E → Fin 4, ∃ x ∈ V, ∃ y ∈ V, ‖x - y‖ = 1 ∧ c x = c y

private lemma finite_obstruction {R : ℝ}
    (h : ∀ c : E → Fin 4, ¬ Transfer.Statement.ProperOnAlgebraicDisk R c) :
    ∃ V : Finset E, Forbidden V ∧ ∀ x ∈ V, ‖x‖ < R := by
  let Edge := {p : E × E // ‖p.1‖ < R ∧ ‖p.2‖ < R ∧ ‖p.1 - p.2‖ = 1}
  let U := fun e : Edge => {c : E → Fin 4 | c e.val.1 = c e.val.2}
  have ho : ∀ e, IsOpen (U e) := by
    intro e
    have hd : IsOpen {p : Fin 4 × Fin 4 | p.1 = p.2} := isOpen_discrete _
    have hx : Continuous (fun c : E → Fin 4 => c e.val.1) := continuous_apply _
    have hy : Continuous (fun c : E → Fin 4 => c e.val.2) := continuous_apply _
    exact hd.preimage (hx.prodMk hy)
  have hc : Set.univ ⊆ ⋃ e, U e := by
    intro c _
    by_contra hn
    apply h c
    intro x y hx hy hxy he
    rw [Metric.mem_ball, dist_zero_right] at hx hy
    exact hn (Set.mem_iUnion.mpr ⟨⟨(x,y), hx, hy, hxy⟩, he⟩)
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U ho hc
  let V := T.image (fun e => e.val.1) ∪ T.image (fun e => e.val.2)
  refine ⟨V, ?_, ?_⟩
  · intro c
    obtain ⟨e, he, hh⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ c))
    exact ⟨e.val.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ he),
      e.val.2, Finset.mem_union_right _ (Finset.mem_image_of_mem _ he), e.property.2.2, hh⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp h1
      exact e.property.1
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp h2
      exact e.property.2.1

private lemma critical_subset {V : Finset E} (hV : Forbidden V) :
    ∃ W ⊆ V, Forbidden W ∧ ∀ x ∈ W, ¬ Forbidden (W.erase x) := by
  let S := V.powerset.filter Forbidden
  have h : V ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl, hV⟩
  obtain ⟨W,hW,hm⟩ := Finset.exists_min_image S Finset.card ⟨V,h⟩
  obtain ⟨hsub,hf⟩ := Finset.mem_filter.mp hW
  have hWV := Finset.mem_powerset.mp hsub
  refine ⟨W,hWV,hf,?_⟩
  intro x hx he
  have hs : W.erase x ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      ((Finset.erase_subset x W).trans hWV), he⟩
  exact (Finset.card_erase_lt_of_mem hx).not_ge (hm _ hs)

private def coords (x : E) : Point := ((x : ℂ).re, (x : ℂ).im)

private lemma coords_inj : Function.Injective coords := by
  intro x y h
  exact Subtype.ext (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

private lemma sq_coords (x y : E) : sqDist (coords x) (coords y) = ‖x - y‖^2 := by
  change sqDist (coords x) (coords y) = ‖(x : ℂ) - (y : ℂ)‖^2
  rw [Complex.sq_norm]
  simp only [sqDist, coords, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, sq]

private lemma unit_coords (x y : E) : sqDist (coords x) (coords y) = 1 ↔ ‖x - y‖ = 1 := by
  rw [sq_coords]
  simpa only [one_pow] using (sq_eq_sq₀ (norm_nonneg (x - y)) (zero_le_one : (0:ℝ) ≤ 1))

theorem five_of_delete {n : ℕ} {p : Fin n → Point} (hn : NoFour p)
    (hd : Statement.DeleteFour p) : Statement.HasFive p := by
  obtain ⟨a, _, _⟩ := hn (fun _ => 0)
  obtain ⟨c, hc⟩ := hd a
  refine ⟨fun i => if i = a then Fin.last 4 else (c i).castSucc, ?_⟩
  intro i j h
  dsimp only
  by_cases hi : i = a
  · by_cases hj : j = a
    · simp [sqDist, hi, hj] at h
    · rw [if_pos hi, if_neg hj]
      exact (Fin.castSucc_ne_last _).symm
  · by_cases hj : j = a
    · rw [if_neg hi, if_pos hj]
      exact Fin.castSucc_ne_last _
    · rw [if_neg hi, if_neg hj]
      exact (Fin.castSucc_injective _).ne (hc i j hi hj h)

theorem compact_exact {r : ℚ} {R : ℝ} (hr : 0 < r) (hrR : (r : ℝ) < R) (hr' : r < 1)
    (h : ∀ c : E → Fin 4, ¬ Transfer.Statement.ProperOnAlgebraicDisk r c) :
    Statement.ExactInside R := by
  obtain ⟨V, hV, hb⟩ := finite_obstruction h
  obtain ⟨W, hWV, hf, hdel⟩ := critical_subset hV
  let e := Fintype.equivFin (↥W)
  let v := fun i => (e.symm i).val
  let p := fun i => coords (v i)
  have hv : Function.Injective v := Subtype.val_injective.comp e.symm.injective
  have ha : Statement.Coordinates p := fun i =>
    (algebraic_complex_iff_coordinates (v i)).mp (mem_algebraicClosure_iff.mp (v i).property)
  have hn : NoFour p := by
    intro c
    let d := fun x : E => if hx : x ∈ W then c (e ⟨x,hx⟩) else (0 : Fin 4)
    obtain ⟨x, hx, y, hy, hxy, he⟩ := hf d
    refine ⟨e ⟨x,hx⟩, e ⟨y,hy⟩, ?_, ?_⟩
    · simpa only [p, v, Equiv.symm_apply_apply] using (unit_coords x y).mpr hxy
    · simpa only [d, dif_pos hx, dif_pos hy] using he
  have hd : Statement.DeleteFour p := by
    intro a
    obtain ⟨c, hc⟩ := not_forall.mp (hdel (v a) (e.symm a).property)
    refine ⟨fun i => c (v i), ?_⟩
    intro i j hi hj hu he
    exact hc ⟨v i, Finset.mem_erase.mpr ⟨hv.ne hi,(e.symm i).property⟩,
      v j, Finset.mem_erase.mpr ⟨hv.ne hj,(e.symm j).property⟩,
      (unit_coords _ _).mp hu, he⟩
  refine ⟨_, p, coords_inj.comp hv, ha, hn, five_of_delete hn hd, hd, r, hr, hrR, hr', ?_⟩
  intro i
  have h0 : coords 0 = (0,0) := rfl
  rw [← h0]
  unfold p
  rw [sq_coords, sub_zero]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb _ (hWV (e.symm i).property)).le 2

end
end Problems.DiskFive.Algebraic
