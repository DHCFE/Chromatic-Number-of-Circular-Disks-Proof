import Problems.DiskFive.Lower.Reuleaux

/-!
The two pieces of the same outer color. The wide piece fits inside a
reflected Reuleaux triangle. The narrow piece fits inside the open diamond
|x-(1-h)| + |y| < 1/2. Cross distances are strictly greater than one.
-/

namespace Problems.DiskFive.Lower

open Problems.DiskFive.Statement

private theorem wide_bounds {h : ℝ} (H : Param h) {w : Point} (hw : wide h w) :
    -1/2 < w.2 ∧ w.2 < 1/2 ∧ -3*h < w.1+h ∧ w.1+h < 0 := by
  obtain ⟨ha, hb, hc⟩ := hw
  simp only [distA, distB, distC, A, B, C, sqDist] at ha hb hc
  have hlo : -1/2 < w.2 := by nlinarith only [hb, sq_nonneg (w.1+h)]
  have hhi : w.2 < 1/2 := by nlinarith only [hc, sq_nonneg (w.1+h)]
  have hs : (w.1+h)^2 < (3*h)^2 := by
    linarith only [hb, hc, H.2, sq_nonneg w.2]
  have hu : w.1+h < 3*h := by nlinarith only [hs, H.1]
  have hv : w.2^2 < 1/4 := by
    linarith only [mul_pos (sub_pos.mpr hlo) (sub_pos.mpr hhi)]
  have hw0 : w.1+h < 0 := by
    by_contra hu0
    have hu' : 0 < 5*h-w.1 := by linarith only [H.1, hu]
    linarith only [mul_nonneg (le_of_not_gt hu0) hu'.le, hv, ha, H.2]
  exact ⟨hlo, hhi, by nlinarith only [hs, H.1], hw0⟩

private noncomputable def reflect (h : ℝ) (p : Point) : Point := (-2*h-p.1, p.2)

private theorem reflect_wide {h : ℝ} (H : Param h) {w : Point}
    (hw : wide h w) : central h (reflect h w) := by
  obtain ⟨hlo, hhi, hxlo, hxhi⟩ := wide_bounds H hw
  obtain ⟨_, hb, hc⟩ := hw
  simp only [central, distA, distB, distC, A, B, C, sqDist, reflect] at hb hc ⊢
  have hh : 0 < 7*h+w.1 := by linarith only [hxlo, H.1]
  refine ⟨?_, by linarith only [hb], by linarith only [hc]⟩
  linarith only [H.2, mul_pos (sub_pos.mpr hlo) (sub_pos.mpr hhi), mul_neg_of_neg_of_pos hxhi hh]

theorem wide_dist {h : ℝ} (H : Param h) {p q : Point}
    (hp : wide h p) (hq : wide h q) : sqDist p q < 1 := by
  have hu := central_dist H (reflect_wide H hp) (reflect_wide H hq)
  simp only [sqDist, reflect] at hu ⊢
  linarith only [hu]

private theorem narrow_right {h : ℝ} (H : Param h) {p : Point} (hp : narrow h p) :
    2*h < p.1 := by
  obtain ⟨hd, _, hb, hc⟩ := hp
  simp only [distB, distC, B, C, sqDist, inside] at hd hb hc
  have hl := (h_bounds H).1
  have hy : -1 < p.2 ∧ p.2 < 1 := by
    constructor <;> nlinarith only [hd, hl, sq_nonneg p.1]
  have hx : -1 < p.1 := by nlinarith only [hd, hl, sq_nonneg p.2]
  have hs : (3*h)^2 < (p.1+h)^2 := by
    rcases le_total 0 p.2 with hpos | hneg
    · linarith only [hb, H.2, mul_nonneg hpos (sub_nonneg.mpr hy.2.le)]
    · linarith only [hc, H.2, mul_nonpos_of_nonpos_of_nonneg hneg (sub_nonneg.mpr hy.1.le)]
  by_contra he
  have hm : 0 ≤ p.1+4*h := by linarith only [hl, hx]
  linarith only [hs, mul_nonneg hm (sub_nonneg.mpr (le_of_not_gt he))]

private theorem narrow_side {h x y : ℝ} (H : Param h) (hx : 2*h < x)
    (hd : x^2 + y^2 ≤ 4/3 - 2*h)
    (he : 1 < (x+h)^2 + (y-1/2)^2) :
    x+y < 3/2-h ∧ 1/2-h < x-y := by
  have hx' : 0 < x-h := by linarith only [hx, H.1]
  have hy : y < 1/2 := by
    by_contra hbad
    have hhi : 1/2 ≤ y := le_of_not_gt hbad
    have hxx : x ≤ 1-h := by
      by_contra htoo
      have hpos : 0 < x+1-h := by linarith only [hx']
      have hy0 : 0 ≤ y+1/2 := by linarith only [hhi]
      linarith only [hd, H.2, mul_pos (sub_pos.mpr (lt_of_not_ge htoo)) hpos,
        mul_nonneg (sub_nonneg.mpr hhi) hy0]
    linarith only [hd, he, H.2, hhi, mul_nonneg H.1.le (sub_nonneg.mpr hxx)]
  constructor
  · by_contra hbad
    have hlarge := le_of_not_gt hbad
    have hpos : 0 < x-(1-h) := by linarith only [hlarge, hy]
    linarith only [hd, H.2, hlarge, mul_pos hpos hx', sq_nonneg (y-1/2)]
  · have hxx : 0 < x+h := by linarith only [hx, H.1]
    by_contra hbad
    have hlow := le_of_not_gt hbad
    have hp : 0 ≤ 1 + (x+h+(1/2-y)) := by linarith only [hxx, hy]
    have hm : 0 ≤ 1 - (x+h+(1/2-y)) := by linarith only [hlow]
    linarith only [mul_nonneg hp hm, he, mul_pos hxx (sub_pos.mpr hy)]

theorem narrow_diamond {h : ℝ} (H : Param h) {p : Point} (hp : narrow h p) :
    1/2-h < p.1+p.2 ∧ p.1+p.2 < 3/2-h ∧
    1/2-h < p.1-p.2 ∧ p.1-p.2 < 3/2-h := by
  have hx := narrow_right H hp
  obtain ⟨hd, _, hb, hc⟩ := hp
  simp only [distB, distC, B, C, sqDist, inside] at hd hb hc
  obtain ⟨hp, hm⟩ := narrow_side H hx hd (by linarith only [hb])
  obtain ⟨hm', hp'⟩ := narrow_side (y := -p.2) H hx
    (by linarith only [hd]) (by linarith only [hc])
  exact ⟨by linarith only [hp'], hp, hm, by linarith only [hm']⟩

private theorem unit_square {a : ℝ} (hl : -1 < a) (hu : a < 1) : a^2 < 1 := by
  linarith only [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hu)]

theorem narrow_dist {h : ℝ} (H : Param h) {p q : Point}
    (hp : narrow h p) (hq : narrow h q) : sqDist p q < 1 := by
  obtain ⟨hpl, hpu, hpml, hpmu⟩ := narrow_diamond H hp
  obtain ⟨hql, hqu, hqml, hqmu⟩ := narrow_diamond H hq
  have hsum : (p.1+p.2-(q.1+q.2))^2 < 1 :=
    unit_square (by linarith only [hpl, hqu]) (by linarith only [hql, hpu])
  have hdiff : (p.1-p.2-(q.1-q.2))^2 < 1 :=
    unit_square (by linarith only [hpml, hqmu]) (by linarith only [hqml, hpmu])
  unfold sqDist
  linarith only [hsum, hdiff]

theorem cross_dist {h : ℝ} (H : Param h) {w n : Point}
    (hw : wide h w) (hn : narrow h n) : 1 < sqDist w n := by
  obtain ⟨hlo, hhi, _, hwu⟩ := wide_bounds H hw
  have hx := narrow_right H hn
  have ht := mul_neg_of_pos_of_neg (sub_pos.mpr hx) hwu
  obtain ⟨ha, _, _⟩ := hw
  obtain ⟨_, _, hb, hc⟩ := hn
  simp only [distA, distB, distC, A, B, C, sqDist] at ha hb hc ⊢
  rcases le_total 0 n.2 with hpos | hneg
  · linarith only [ha, hb, ht, H.2, mul_nonneg hpos (sub_nonneg.mpr hhi.le)]
  · linarith only [ha, hc, ht, H.2, mul_nonpos_of_nonpos_of_nonneg hneg (sub_nonneg.mpr hlo.le)]

theorem wing_dist {h : ℝ} (H : Param h) {p q : Point}
    (hp : wing h p) (hq : wing h q) : sqDist p q ≠ 1 := by
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact (wide_dist H hp hq).ne
  · exact (cross_dist H hp hq).ne'
  · rw [dist_symm]
    exact (cross_dist H hq hp).ne'
  · exact (narrow_dist H hp hq).ne

end Problems.DiskFive.Lower
