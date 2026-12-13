import Problems.DiskFive.WindowStatement
import Problems.DiskFive.Semicircle
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

/-!
Exact finite enumeration without evaluating polar angles. Viewed from the
strictly feasible direction c, boundary points are ordered by det(c,p)/dot(p,c).
The least such value supplies the anchor. Conversely a small tilt turns each
half-open window into a strict open semicircle on the given finite input.
-/
namespace Problems.DiskFive.Windows

open Problems.DiskFive.Statement Problems.DiskFive.WindowStatement

/-- On the open half-plane seen from c, comparing slopes from c resolves the
orientation and selects the correct end of the diameter in the collinear case. -/
private theorem ordered_pair (a p c : Point) (ha : sqDist a (0, 0) = 1)
    (ha' : 0 < dot a c) (hp' : 0 < dot p c)
    (hle : det c a / dot a c ≤ det c p / dot p c) :
    0 < det a p ∨ (det a p = 0 ∧ 0 < dot a p) := by
  have hc : 0 < dot c c := by
    have h : dot c c * sqDist a (0, 0) = (dot a c)^2 + (det c a)^2 := by
      simp only [sqDist, sub_zero, dot, det]
      ring
    rw [ha, mul_one] at h
    rw [h]
    exact add_pos_of_pos_of_nonneg (pow_pos ha' 2) (sq_nonneg _)
  have hcross : dot c c * det a p = det c p * dot a c - det c a * dot p c := by
    unfold dot det
    ring
  have hn : 0 ≤ det a p := by
    apply nonneg_of_mul_nonneg_right _ hc
    rw [hcross]
    exact sub_nonneg.mpr ((div_le_div_iff₀ ha' hp').mp hle)
  rcases eq_or_lt_of_le hn with he | hlt
  · right
    refine ⟨he.symm, ?_⟩
    have h : dot p c * sqDist a (0, 0) = dot a p * dot a c + det a p * det a c := by
      simp only [sqDist, sub_zero, dot, det]
      ring
    rw [ha, mul_one, ← he, zero_mul, add_zero] at h
    rw [h] at hp'
    exact pos_of_mul_pos_left hp' ha'.le
  · exact Or.inl hlt

/-- A positive angle or the included endpoint remains strictly on the positive
side after a small tilt. The excluded antipodal endpoint would fail here. -/
private theorem tilt (x y : ℝ) (h : 0 < y ∨ (y = 0 ∧ 0 < x)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ → 0 < y + t * x := by
  rcases h with hy | ⟨rfl, hx⟩
  · let M := max (-x) 0
    have hM : 0 ≤ M := le_max_right _ _
    have hden : 0 < M + 1 := by linarith only [hM]
    refine ⟨y / (M + 1), div_pos hy hden, ?_⟩
    intro t ht ht'
    have hs := (le_div_iff₀ hden).mp ht'
    have hbound : -x ≤ M := le_max_left _ _
    linarith only [ht, hs, mul_le_mul_of_nonneg_left hbound ht.le]
  · exact ⟨1, zero_lt_one, fun _ ht _ => by simpa only [zero_add] using mul_pos ht hx⟩

/-- Only selected points are constrained. Padding the remaining positions by
the origin lets us apply the finite radius lemma, also for an empty selection. -/
private theorem fits_window {n : ℕ} (p : Fin n → Point)
    (hp : ∀ i, sqDist (p i) (0, 0) ≤ 1) (K : Fin n → Prop) (a : Point)
    (hw : ∀ i, K i → Boundary p i →
      0 < det a (p i) ∨ (det a (p i) = 0 ∧ 0 < dot a (p i))) :
    FitsOn p K := by
  classical
  let q : Fin n → Point := fun i => if K i then p i else (0, 0)
  have hq : ∀ i, sqDist (q i) (0, 0) ≤ 1 := by
    intro i
    by_cases hi : K i
    · simpa only [q, if_pos hi] using hp i
    · simp [q, hi, sqDist]
  have hsmall : ∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      Boundary q i → 0 < det a (q i) + t * dot a (q i) := by
    intro i
    by_cases hb : Boundary q i
    · have hi : K i := by
        by_contra h
        simp [Boundary, q, h, sqDist] at hb
      have he : q i = p i := if_pos hi
      have hb' : Boundary p i := by simpa only [Boundary, he] using hb
      obtain ⟨δ, hδ, hδ'⟩ := tilt _ _ (hw i hi hb')
      exact ⟨δ, hδ, fun t ht ht' _ => by rw [he]; exact hδ' t ht ht'⟩
    · exact ⟨1, zero_lt_one, fun _ _ _ h => (hb h).elim⟩
  obtain ⟨δ, hδ, hδ'⟩ := Solution.uniformSmall
    (fun i t => Boundary q i → 0 < det a (q i) + t * dot a (q i)) hsmall
  let u : Point := (-a.2 + δ * a.1, a.1 + δ * a.2)
  have hu : ∀ i, sqDist (q i) (0, 0) = 1 → 0 < dot (q i) u := by
    intro i hi
    have h : dot (q i) u = det a (q i) + δ * dot a (q i) := by
      simp only [u, dot, det]
      ring
    rw [h]
    exact hδ' δ hδ le_rfl i hi
  obtain ⟨c, r, hr, hr', hc⟩ := Solution.fits_of_dots q hq u hu
  refine ⟨c, r, hr, hr', ?_⟩
  intro i hi
  simpa only [q, if_pos hi] using hc i

theorem WindowCriterion : WindowStatement.WindowCriterion := by
  classical
  intro n p hp K
  constructor
  · rintro ⟨c, r, hr, hr', hc⟩
    by_cases hb : ∃ i, Boundary p i
    · right
      let S := Finset.univ.filter (fun i => K i ∧ Boundary p i)
      have hS : ∀ i, i ∈ S ↔ K i ∧ Boundary p i := by
        intro i
        simp [S]
      by_cases hn : S.Nonempty
      · let slope (i : Fin n) := det c (p i) / dot (p i) c
        obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image S slope hn
        obtain ⟨haK, hab⟩ := (hS a).mp ha
        refine ⟨a, hab, ?_⟩
        intro i hi hib
        exact ordered_pair (p a) (p i) c hab
          (Solution.inward (p a) c hr hr' (hc a haK) hab)
          (Solution.inward (p i) c hr hr' (hc i hi) hib)
          (hmin i ((hS i).mpr ⟨hi, hib⟩))
      · obtain ⟨a, ha⟩ := hb
        exact ⟨a, ha, fun i hi hib => (hn ⟨i, (hS i).mpr ⟨hi, hib⟩⟩).elim⟩
    · exact Or.inl hb
  · rintro (hb | ⟨a, _, ha⟩)
    · exact fits_window p hp K (0, 0) (fun i _ hi => (hb ⟨i, hi⟩).elim)
    · exact fits_window p hp K (p a) ha

theorem SearchCriterion : WindowStatement.SearchCriterion := by
  intro n p hp
  constructor
  · rintro ⟨K, hf, hn⟩
    rcases (WindowCriterion n p hp K).mp hf with hb | ⟨a, hab, hw⟩
    · left
      refine ⟨hb, ?_⟩
      intro color
      obtain ⟨i, j, _, _, hd, he⟩ := hn color
      exact ⟨i, j, hd, he⟩
    · right
      refine ⟨a, hab, ?_⟩
      intro color
      obtain ⟨i, j, hi, hj, hd, he⟩ := hn color
      exact ⟨i, j, hw i hi, hw j hj, hd, he⟩
  · rintro (⟨hb, hn⟩ | ⟨a, hab, hn⟩)
    · refine ⟨fun _ => True, (WindowCriterion n p hp _).mpr (Or.inl hb), ?_⟩
      intro color
      obtain ⟨i, j, hd, he⟩ := hn color
      exact ⟨i, j, trivial, trivial, hd, he⟩
    · exact ⟨Window p a, (WindowCriterion n p hp _).mpr
        (Or.inr ⟨a, hab, fun _ h => h⟩), hn⟩

end Problems.DiskFive.Windows
