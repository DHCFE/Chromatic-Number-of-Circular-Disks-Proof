import Problems.DiskFive.SharpGeometryStatement
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
Sharp endpoint estimates. The only estimate that loses its strictness at
the threshold is the mixed pair at t = s. All calculations are exact.
-/
namespace Problems.DiskFive.SharpGeometry

open Problems.DiskFive.Statement Problems.DiskFive.SharpGeometryStatement
open Problems.DiskFive.GeometryStatement (norm2 x fp fm plus)

private theorem bounds {H s R : ℝ} (h : Parameters H s R) :
    866/1000 < H ∧ H < 867/1000 ∧ 57/100 < s ∧ s < 58/100 ∧
    s^2 = 1/3 ∧ 3/4 < R^2 ∧ 86/100 < R ∧ R < 87/100 := by
  obtain ⟨hh, hh2, hs, hr, hr1, hr2⟩ := h
  have hl : 866/1000 < H := by nlinarith only [hh, hh2]
  have hu : H < 867/1000 := by nlinarith only [hh, hh2]
  have hs2 : s^2 = 1/3 := by rw [hs]; linarith only [hh2]
  have hr3 : 3/4 < R^2 := by linarith only [hu, hs, hr1]
  exact ⟨hl, hu, by linarith only [hl, hs], by linarith only [hu, hs], hs2, hr3,
    by nlinarith only [hr, hr3], by nlinarith only [hr2]⟩

private theorem square_bound {a r : ℝ} (hl : -r < a) (hu : a < r) : a^2 < r^2 := by
  have hp : 0 < r + a := by linarith only [hl]
  linarith only [mul_pos hp (sub_pos.mpr hu)]

theorem SharpCosine : SharpGeometryStatement.SharpCosine := by
  intro H s R t h ht htr
  obtain ⟨hl, _, hsl, hsu, hs2, hr3, _, hr4⟩ := bounds h
  have hr1 := h.2.2.2.2.1
  have hr2 := h.2.2.2.2.2
  have hden : 0 < 2*t := by linarith only [ht]
  refine ⟨?_, ?_, by linarith only [hl], ?_, ?_⟩
  · apply div_pos _ hden
    linarith only [sq_nonneg t, hr2]
  · have ht' := htr.trans hr4
    apply (div_lt_iff₀ hden).mpr
    linarith only [hr3, ht', mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht'.le)]
  · intro hts
    apply (div_lt_iff₀ hden).mpr
    have hp : 0 ≤ t + s - 1 := by linarith only [ht, hsl]
    linarith only [hr1, hs2, mul_nonneg (sub_nonneg.mpr hts.le) hp]
  · intro hst
    apply (sub_lt_iff_lt_add).mpr
    apply (div_lt_iff₀ hden).mpr
    have hp : 0 ≤ 1 - s := by linarith only [hsu]
    linarith only [hr1, hs2, mul_nonneg (sub_nonneg.mpr hst) hp]

/-- Exact equality at the limiting parameters is avoided by a strict slope
bound for C. This is the estimate needed for the two mixed endpoints. -/
private theorem mixed {H s t c S : ℝ} (hh : 3/5 < H) (hh2 : H^2 = 3/4)
    (hhs : 2*H*s = 1) (ht : s ≤ t) (hc : 0 < c) (hcu : c < 3/5)
    (hs : 0 < S) (hs2 : S^2 = 1 - c^2) (hd : c - 1/2 < (t - s)/2) :
    1 < 2*H*(t - c) + S := by
  have hh0 : 0 < H := by linarith only [hh]
  rcases le_total c (1/2) with hle | hge
  · have hsh : H ≤ S := by nlinarith only [hc, hle, hs2, hs, hh2]
    have hpos : 0 < (t - s) - (c - 1/2) := by linarith only [ht, hd]
    linarith only [mul_pos hh0 hpos, hsh, hhs]
  · have hsl : 4/5 < S := by nlinarith only [hs, hs2, hc, hcu]
    have hsh : H - (c - 1/2) ≤ S := by
      have hpos : 0 ≤ H + S - (c + 1/2) := by linarith only [hh, hsl, hcu]
      have hprod := mul_nonneg (sub_nonneg.mpr hge) hpos
      by_contra h
      have h' := mul_pos (sub_pos.mpr (lt_of_not_ge h)) (add_pos hh0 hs)
      linarith only [h', hprod, hs2, hh2]
    have hpos : 0 < (t - s) - 2*(c - 1/2) := by linarith only [hd]
    have hprod := mul_nonneg (show 0 ≤ 2*H-1 by linarith only [hh]) (sub_nonneg.mpr hge)
    linarith only [mul_pos hh0 hpos, hprod, hsh, hhs]

theorem SharpEndpoints : SharpGeometryStatement.SharpEndpoints := by
  intro H s R t S h hst htr hs hs2
  obtain ⟨hl, hu, hsl, _, _, hr3, hr4, hr5⟩ := bounds h
  have hh2 := h.2.1
  have hhs : 2*H*s = 1 := by rw [h.2.2.1]; linarith only [hh2]
  have ht : 49/100 ≤ t := by linarith only [hsl, hst]
  obtain ⟨hc, hcu, hh, _, hd⟩ := SharpCosine H s R t h ht htr
  have hm := mixed hh hh2 hhs hst hc hcu hs hs2 (hd hst)
  have he : cosine t R * (2*t) = 1 + t^2 - R^2 :=
    div_mul_cancel₀ _ (show 0 < 2*t by linarith only [ht]).ne'
  have hf : (t - H)^2 < (7/10)^2 :=
    square_bound (by linarith only [ht, hu]) (by linarith only [htr, hr5, hl])
  have hb : (t - 2*cosine t R)^2 < R^2 :=
    square_bound (by linarith only [ht, hcu, hr4]) (by linarith only [htr, hc])
  simp only [Interior, norm2, sqDist, plus, x, upper, lower, fp, fm, sub_zero, zero_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hm⟩
  all_goals linarith only [hs2, hh2, he, hm, hf, hb, hr3]

theorem SharpVisibility : SharpGeometryStatement.SharpVisibility := by
  intro H s R t ρ e h ht ht' he hi hρ hρ2
  obtain ⟨hl, hu, _, _, _, hr3, _, _⟩ := bounds h
  have htop : ρ < 87/100 := by
    unfold Interior at hi
    nlinarith only [hi, hρ2, h.2.2.2.2.2]
  have hbot : 1/4 ≤ ρ := by
    simp only [norm2, sqDist, plus, x, sub_zero, zero_add] at he hρ2
    have hfirst : 0 ≤ 1 + e.1 := by nlinarith only [he, sq_nonneg e.2]
    have ht0 : 0 ≤ t := by linarith only [ht]
    have hs : (1 - t)^2 ≤ ρ^2 := by
      linarith only [he, hρ2, mul_nonneg ht0 hfirst]
    nlinarith only [hs, ht', hρ]
  have hb : (ρ - H)^2 < (7/10)^2 :=
    square_bound (by linarith only [hbot, hu]) (by linarith only [htop, hl])
  exact ⟨hbot, by linarith only [hb, hr3]⟩

theorem TriangleRadius : SharpGeometryStatement.TriangleRadius := by
  intro a b c hab hbc hca
  by_cases ha : 1/3 ≤ norm2 a
  · exact Or.inl ha
  by_cases hb : 1/3 ≤ norm2 b
  · exact Or.inr (Or.inl hb)
  right
  right
  simp only [norm2, sqDist, sub_zero] at hab hbc hca ha hb ⊢
  linarith only [hab, hbc, hca, ha, hb, sq_nonneg (a.1 + b.1 + c.1),
    sq_nonneg (a.2 + b.2 + c.2)]

end Problems.DiskFive.SharpGeometry
