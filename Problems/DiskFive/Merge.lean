import Problems.DiskFive.MergeStatement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Two rows that contain a short entry and three columns that contain a long
entry would force a unit-distance K₂,₃. We select exactly these five points
by the intermediate value theorem. No local path connectedness is used.
-/
namespace Problems.DiskFive.Merge

open Problems.DiskFive.Statement Problems.DiskFive.MergeStatement

private theorem positive_norm {a : Point} (ha : a ≠ (0, 0)) : 0 < dot a a := by
  unfold dot
  by_cases h : a.1 = 0
  · have hy : a.2 ≠ 0 := fun he => ha (Prod.ext h he)
    linarith only [sq_nonneg a.1, sq_pos_of_ne_zero hy]
  · linarith only [sq_nonneg a.2, sq_pos_of_ne_zero h]

private theorem no_third_direction (a b c : Point)
    (ha : a ≠ (0, 0)) (hb : b ≠ (0, 0))
    (hab : dot a b = 0) (hac : dot a c = 0) (hbc : dot b c = 0) :
    c = (0, 0) := by
  have h : dot a a * dot b b = (dot a b)^2 + (a.1*b.2 - a.2*b.1)^2 := by
    unfold dot
    ring
  have hd : a.1*b.2 - a.2*b.1 ≠ 0 := by
    intro he
    have hp := mul_pos (positive_norm ha) (positive_norm hb)
    rw [hab, he] at h
    linarith only [h, hp]
  unfold dot at hac hbc
  apply Prod.ext
  · have he : (a.1*b.2 - a.2*b.1)*c.1 = 0 := by
      have h1 := congrArg (fun z : ℝ => z*b.2) hac
      have h2 := congrArg (fun z : ℝ => z*a.2) hbc
      linarith only [h1, h2]
    exact (mul_eq_zero.mp he).resolve_left hd
  · have he : (a.1*b.2 - a.2*b.1)*c.2 = 0 := by
      have h1 := congrArg (fun z : ℝ => z*b.1) hac
      have h2 := congrArg (fun z : ℝ => z*a.1) hbc
      linarith only [h1, h2]
    exact (mul_eq_zero.mp he).resolve_left hd

private theorem diff_ne {a b : Point} (h : a ≠ b) :
    (a.1 - b.1, a.2 - b.2) ≠ (0, 0) := by
  intro he
  obtain ⟨hx, hy⟩ := Prod.mk.inj he
  exact h (Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy))

/-- Two distinct common unit neighbors have the same midpoint as the centers. -/
private theorem midpoint (a b u v : Point) (hab : a ≠ b) (huv : u ≠ v)
    (hau : sqDist a u = 1) (hbu : sqDist b u = 1)
    (hav : sqDist a v = 1) (hbv : sqDist b v = 1) :
    u.1 + v.1 - a.1 - b.1 = 0 ∧ u.2 + v.2 - a.2 - b.2 = 0 := by
  apply Prod.mk.inj
  apply no_third_direction _ _ _ (diff_ne hab) (diff_ne huv)
  all_goals
    simp only [dot, sqDist] at hau hbu hav hbv ⊢
    linarith only [hau, hbu, hav, hbv]

theorem NoK23 : MergeStatement.NoK23 := by
  intro a b u v w hab huv huw hau hbu hav hbv haw hbw
  obtain ⟨hv1, hv2⟩ := midpoint a b u v hab huv hau hbu hav hbv
  obtain ⟨hw1, hw2⟩ := midpoint a b u w hab huw hau hbu haw hbw
  exact Prod.ext (by linarith only [hv1, hw1]) (by linarith only [hv2, hw2])

private theorem symmetric (a b : Point) : sqDist a b = sqDist b a := by
  unfold sqDist
  ring

private theorem continuous_sqDist (a : Point) : Continuous (fun x => sqDist x a) := by
  unfold sqDist
  exact ((continuous_fst.sub continuous_const).pow 2).add
    ((continuous_snd.sub continuous_const).pow 2)

theorem MergeBound : MergeStatement.MergeBound := by
  intro K L hK hL hr hc h b hb v hv
  obtain ⟨a, ha, u, hu, hlo⟩ := h
  by_contra hn
  have hhi := lt_of_not_ge hn
  have column : ∀ y ∈ L, ∀ x ∈ K, ∀ z ∈ K, sqDist x y < 1 → sqDist z y ≤ 1 := by
    intro y hy x hx z hz hxy
    rw [symmetric] at hxy ⊢
    exact hc y hy x hx z hz hxy
  have hbu : sqDist b u = 1 := by
    apply le_antisymm (column u hu a ha b hb hlo)
    exact le_of_not_gt (fun h => hn (hr b hb u hu v hv h))
  have cross : ∀ x ∈ K, ∀ y ∈ L, sqDist x u < 1 → 1 < sqDist b y → sqDist x y = 1 := by
    intro x hx y hy hs hl
    apply le_antisymm (hr x hx u hu y hy hs)
    exact le_of_not_gt (fun h => hl.not_ge (column y hy x hx b hb h))
  have hrow := hK.intermediate_value ha hb (continuous_sqDist u).continuousOn
  have hcol := hL.intermediate_value hu hv
    (show Continuous (fun z => sqDist b z) by
      simp_rw [symmetric b]
      exact continuous_sqDist b).continuousOn
  obtain ⟨a', ha', ha₁⟩ := hrow (show (sqDist a u + 1)/2 ∈ Set.Icc (sqDist a u) (sqDist b u)
    from ⟨by linarith only [hlo], by linarith only [hlo, hbu]⟩)
  obtain ⟨v', hv', hv₁⟩ := hcol (show (2 + sqDist b v)/3 ∈ Set.Icc (sqDist b u) (sqDist b v)
    from ⟨by linarith only [hbu, hhi], by linarith only [hhi]⟩)
  obtain ⟨v'', hv'', hv₂⟩ := hcol (show (1 + 2*sqDist b v)/3 ∈ Set.Icc (sqDist b u) (sqDist b v)
    from ⟨by linarith only [hbu, hhi], by linarith only [hhi]⟩)
  dsimp only at ha₁ hv₁ hv₂
  have haa : a ≠ a' := by rintro rfl; linarith only [hlo, ha₁]
  have hvv : v ≠ v' := by rintro rfl; linarith only [hhi, hv₁]
  have hvv' : v ≠ v'' := by rintro rfl; linarith only [hhi, hv₂]
  have hs : sqDist a' u < 1 := by linarith only [hlo, ha₁]
  have hl₁ : 1 < sqDist b v' := by linarith only [hhi, hv₁]
  have hl₂ : 1 < sqDist b v'' := by linarith only [hhi, hv₂]
  have he := NoK23 a a' v v' v'' haa hvv hvv'
    (cross a ha v hv hlo hhi) (cross a' ha' v hv hs hhi)
    (cross a ha v' hv' hlo hl₁) (cross a' ha' v' hv' hs hl₁)
    (cross a ha v'' hv'' hlo hl₂) (cross a' ha' v'' hv'' hs hl₂)
  rw [he] at hv₁
  linarith only [hhi, hv₁, hv₂]

end Problems.DiskFive.Merge
