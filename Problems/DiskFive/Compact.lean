import Problems.DiskFive.CompactStatement
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
The product of the discrete four-element color sets is compact. Its open
cover by monochromatic-edge conditions has a finite subcover. We use all
endpoints in that subcover and verify the radius of the resulting finite set.
-/
namespace Problems.DiskFive.Compact

open Problems.DiskFive.Statement Problems.DiskFive.CompactStatement

private theorem smaller_disk {n : ℕ} (p : Fin n → Point) {R : ℝ} (hR : 0 < R)
    (hn : NoFour p) (hp : ∀ i, sqDist (p i) (0, 0) < R^2) :
    ∃ r : ℝ, 0 ≤ r ∧ r < R ∧ ∀ i, sqDist (p i) (0, 0) ≤ r^2 := by
  obtain ⟨i, _, _⟩ := hn (fun _ => 0)
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => sqDist (p i) (0, 0)) ⟨i, Finset.mem_univ _⟩
  let m := sqDist (p j) (0, 0)
  have hm : 0 ≤ m := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hm' : m < R^2 := hp j
  have hden : 0 < 2*R := by linarith only [hR]
  let r := (m + R^2) / (2*R)
  have he : r * (2*R) = m + R^2 := div_mul_cancel₀ _ hden.ne'
  refine ⟨r, div_nonneg (add_nonneg hm (sq_nonneg _)) hden.le, ?_, ?_⟩
  · apply (div_lt_iff₀ hden).mpr
    linarith only [hm']
  · intro k
    have hmr : m ≤ r^2 := by linarith only [he, sq_nonneg (R-r)]
    exact (hj k (Finset.mem_univ _)).trans hmr

private theorem from_open {R : ℝ} (hR : 0 < R) (h : OpenNoFour R) : FiniteInside R := by
  classical
  let Edge := {z : Point × Point // sqDist z.1 (0, 0) < R^2 ∧
    sqDist z.2 (0, 0) < R^2 ∧ sqDist z.1 z.2 = 1}
  let U := fun z : Edge => {c : Point → Fin 4 | c z.val.1 = c z.val.2}
  have hu : ∀ z, IsOpen (U z) := by
    intro z
    have hdiag : IsOpen {w : Fin 4 × Fin 4 | w.1 = w.2} := isOpen_discrete _
    have h1 : Continuous (fun c : Point → Fin 4 => c z.val.1) := continuous_apply _
    have h2 : Continuous (fun c : Point → Fin 4 => c z.val.2) := continuous_apply _
    exact hdiag.preimage (h1.prodMk h2)
  have hcover : Set.univ ⊆ ⋃ z, U z := by
    intro c _
    obtain ⟨a, b, ha, hb, hd, hc⟩ := h c
    exact Set.mem_iUnion.mpr ⟨⟨(a,b), ha, hb, hd⟩, hc⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U hu hcover
  let V := T.image (fun z => z.val.1) ∪ T.image (fun z => z.val.2)
  have hv : ∀ a ∈ V, sqDist a (0, 0) < R^2 := by
    intro a ha
    rcases Finset.mem_union.mp ha with h1 | h2
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h1
      exact z.property.1
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h2
      exact z.property.2.1
  let e := Fintype.equivFin (↥V)
  let p := fun i => (e.symm i).val
  have hp : Function.Injective p := Subtype.val_injective.comp e.symm.injective
  have hn : NoFour p := by
    intro color
    let c := fun a : Point => if ha : a ∈ V then color (e ⟨a,ha⟩) else (0 : Fin 4)
    obtain ⟨z, hz, hcz⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ c))
    have ha : z.val.1 ∈ V := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)
    have hb : z.val.2 ∈ V := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
    have he : c z.val.1 = c z.val.2 := hcz
    refine ⟨e ⟨z.val.1, ha⟩, e ⟨z.val.2, hb⟩, ?_, ?_⟩
    · simpa only [p, Equiv.symm_apply_apply] using z.property.2.2
    · simpa only [c, dif_pos ha, dif_pos hb] using he
  exact ⟨_, p, hp, hn, smaller_disk p hR hn (fun i => hv _ (e.symm i).property)⟩

theorem OpenCompactness : CompactStatement.OpenCompactness := by
  intro R hR
  refine ⟨from_open hR, ?_⟩
  rintro ⟨n, p, _, hn, r, hr, hr', hp⟩
  intro color
  obtain ⟨i, j, hd, hc⟩ := hn (fun i => color (p i))
  have hlt : r^2 < R^2 := by nlinarith only [hr, hr']
  exact ⟨p i, p j, (hp i).trans_lt hlt, (hp j).trans_lt hlt, hd, hc⟩

theorem MainBridge : CompactStatement.MainBridge := by
  intro R hR hr ho
  obtain ⟨n, p, hi, hn, r, hr0, hrR, hp⟩ := (OpenCompactness R hR).mp ho
  exact ⟨n, p, hi, ⟨(0, 0), r, hr0, hrR.trans_le hr, hp⟩, hn⟩

end Problems.DiskFive.Compact
