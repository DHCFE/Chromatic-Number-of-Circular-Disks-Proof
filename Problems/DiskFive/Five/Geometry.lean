import Problems.DiskFive.Five.Statement
import Problems.DiskFive.Lower.Patches

/-!
The unit-disk restriction of the left-hand five-coloring in Fig. 9 of
D. H. J. Polymath (2021). The narrow pieces of Fig. 8 are split in two.
Three alternate halves receive a common fifth color.
-/
namespace Problems.DiskFive.Five

open Problems.DiskFive.Statement Problems.DiskFive.Lower

def unitDisk (p : Point) : Prop := p.1^2 + p.2^2 ≤ 1

def tip (h : ℝ) (p : Point) : Prop :=
  unitDisk p ∧ distA h p < 1 ∧ 1 < distB h p ∧ 1 < distC h p

def mainPatch (h : ℝ) (p : Point) : Prop := wide h p ∨ (tip h p ∧ p.2 ≤ 0)

def extra (h : ℝ) (p : Point) : Prop := tip h p ∧ 0 ≤ p.2

theorem cycle_disk {h : ℝ} (H : Param h) {p : Point} (hp : unitDisk p) :
    unitDisk (cycle h p) := by
  have he := cycle_dist H p (0, 0)
  simp only [sqDist, cycle, sub_zero, mul_zero, zero_div, neg_zero, zero_add] at he
  simp only [unitDisk, cycle] at hp ⊢
  linarith only [he, hp]

theorem cover_unit {h : ℝ} (H : Param h) {p : Point} (hp : unitDisk p) :
    distA h p < 1 ∨ distB h p < 1 ∨ distC h p < 1 := by
  by_contra Hneg
  have a := le_of_not_gt (fun ha => Hneg (Or.inl ha))
  have b := le_of_not_gt (fun hb => Hneg (Or.inr (Or.inl hb)))
  have c := le_of_not_gt (fun hc => Hneg (Or.inr (Or.inr hc)))
  simp only [distA, distB, distC, sqDist, A, B, C, unitDisk] at a b c hp
  have ha : 0 ≤ 1/3 - 4*h*p.1 := by linarith only [a, hp, H.2]
  have hb : 0 ≤ 1/3 + 2*h*p.1 - p.2 := by linarith only [b, hp, H.2]
  have hc : 0 ≤ 1/3 + 2*h*p.1 + p.2 := by linarith only [c, hp, H.2]
  linarith only [a, b, c, H.2, mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg hc ha,
    congrArg (fun t => t*p.1^2) H.2]

private theorem bounds {p : Point} (hp : unitDisk p) :
    -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 := by
  unfold unitDisk at hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hp, sq_nonneg (p.1+1), sq_nonneg p.2]
  · linarith only [hp, sq_nonneg (p.1-1), sq_nonneg p.2]
  · linarith only [hp, sq_nonneg (p.2+1), sq_nonneg p.1]
  · linarith only [hp, sq_nonneg (p.2-1), sq_nonneg p.1]

private theorem right_tip {h : ℝ} (H : Param h) {p : Point} (hp : tip h p) :
    2*h < p.1 := by
  obtain ⟨hd, _, hb, hc⟩ := hp
  obtain ⟨hx, _, hyl, hyu⟩ := bounds hd
  simp only [distB, distC, B, C, sqDist] at hb hc
  have hs : (3*h)^2 < (p.1+h)^2 := by
    rcases le_total 0 p.2 with hpos | hneg
    · linarith only [hb, H.2, mul_nonneg hpos (sub_nonneg.mpr hyu)]
    · linarith only [hc, H.2, mul_nonpos_of_nonpos_of_nonneg hneg (sub_nonneg.mpr hyl)]
  by_contra he
  have hm : 0 ≤ p.1+4*h := by linarith only [(h_bounds H).1, hx]
  linarith only [hs, mul_nonneg hm (sub_nonneg.mpr (le_of_not_gt he))]

private theorem half_dist {h : ℝ} (H : Param h) {p q : Point}
    (hp : tip h p) (hq : tip h q) (hy : 0 ≤ p.2*q.2) : sqDist p q < 1 := by
  have hxp := right_tip H hp
  have hxq := right_tip H hq
  have hx : (p.1-q.1)^2 < (1-2*h)^2 :=
    sq_lt_sq' (by linarith only [hxp, (bounds hq.1).2.1])
      (by linarith only [hxq, (bounds hp.1).2.1])
  have hmax (z : Point) (hz : tip h z) : z.2^2 < 1-(2*h)^2 := by
    have hz' := right_tip H hz
    have hd := hz.1
    unfold unitDisk at hd
    have hpos : 0 < z.1+2*h := by linarith only [hz', H.1]
    linarith only [hd, mul_pos (sub_pos.mpr hz') hpos]
  have hy' : (p.2-q.2)^2 < 1-(2*h)^2 := by
    rcases le_total (p.2^2) (q.2^2) with hle | hle
    · have hpp : p.2^2 ≤ p.2*q.2 := by
        by_contra bad
        have he : 0 ≤ (q.2^2-p.2^2)*p.2^2 :=
          mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _)
        have ht := mul_self_lt_mul_self hy (lt_of_not_ge bad)
        linarith only [he, ht]
      linarith only [hpp, hy, hmax q hq]
    · have hqq : q.2^2 ≤ p.2*q.2 := by
        by_contra bad
        have he : 0 ≤ (p.2^2-q.2^2)*q.2^2 :=
          mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _)
        have ht := mul_self_lt_mul_self hy (lt_of_not_ge bad)
        linarith only [he, ht]
      linarith only [hqq, hy, hmax p hp]
  unfold sqDist
  linarith only [hx, hy', (h_bounds H).1]

private theorem cross_tip {h : ℝ} (H : Param h) {w p : Point}
    (hw : wide h w) (hp : tip h p) : 1 < sqDist w p := by
  have hx := right_tip H hp
  obtain ⟨ha, hb, hc⟩ := hw
  obtain ⟨_, _, hpb, hpc⟩ := hp
  simp only [distA, distB, distC, A, B, C, sqDist] at ha hb hc hpb hpc ⊢
  have hlo : -1/2 < w.2 := by nlinarith only [hb, sq_nonneg (w.1+h)]
  have hhi : w.2 < 1/2 := by nlinarith only [hc, sq_nonneg (w.1+h)]
  have hwu : w.1+h < 0 := by
    have hs : (w.1+h)^2 < (3*h)^2 := by linarith only [hb, hc, H.2, sq_nonneg w.2]
    have hu : w.1+h < 3*h := by nlinarith only [hs, H.1]
    have hu' : 0 < 5*h-w.1 := by linarith only [H.1, hu]
    by_contra hbad
    linarith only [mul_nonneg (le_of_not_gt hbad) hu'.le,
      mul_pos (sub_pos.mpr hlo) (sub_pos.mpr hhi), ha, H.2]
  have ht := mul_neg_of_pos_of_neg (sub_pos.mpr hx) hwu
  rcases le_total 0 p.2 with hpos | hneg
  · linarith only [ha, hpb, ht, H.2, mul_nonneg hpos (sub_nonneg.mpr hhi.le)]
  · linarith only [ha, hpc, ht, H.2, mul_nonpos_of_nonpos_of_nonneg hneg (sub_nonneg.mpr hlo.le)]

theorem main_dist {h : ℝ} (H : Param h) {p q : Point}
    (hp : mainPatch h p) (hq : mainPatch h q) : sqDist p q ≠ 1 := by
  rcases hp with hp | ⟨hp, hpy⟩ <;> rcases hq with hq | ⟨hq, hqy⟩
  · exact (wide_dist H hp hq).ne
  · exact (cross_tip H hp hq).ne'
  · rw [dist_symm]
    exact (cross_tip H hq hp).ne'
  · exact (half_dist H hp hq (mul_nonneg_of_nonpos_of_nonpos hpy hqy)).ne

theorem extra_dist {h : ℝ} (H : Param h) {p q : Point}
    (hp : extra h p) (hq : extra h q) : sqDist p q < 1 :=
  half_dist H hp.1 hq.1 (mul_nonneg hp.2 hq.2)

theorem cycle_thrice {h : ℝ} (H : Param h) (p : Point) :
    cycle h (cycle h (cycle h p)) = p := by
  apply Prod.ext <;> simp only [cycle] <;>
    linarith only [congrArg (fun t => t*p.1) H.2, congrArg (fun t => t*p.2) H.2,
      congrArg (fun t => t*h*p.1) H.2, congrArg (fun t => t*h*p.2) H.2]

/-- Points in two different fifth-color halves have distance greater than 1.
The dot product of their displacement vectors from B is negative. -/
theorem adjacent_extra {h : ℝ} (H : Param h) {p q : Point}
    (hp : extra h p) (hq : extra h (cycle h q)) : 1 < sqDist p q := by
  have hx := right_tip H hp.1
  have hu := right_tip H hq.1
  have hy := (bounds hp.1.1).2.2.2
  have h₁ : 3*h*p.2-p.1/2-2*h < 0 := by
    linarith only [hx, mul_le_mul_of_nonneg_left hy H.1.le]
  have h₂ : 0 ≤ 3*h*p.1+p.2/2 := by
    have ht : 0 < p.1 := by linarith only [hx, H.1]
    linarith only [mul_pos H.1 ht, hp.2]
  have qx : q.1+h = -((cycle h q).1-2*h)/2 - 3*h*(cycle h q).2 := by
    simp only [cycle]
    linarith only [congrArg (fun t => t*q.1) H.2]
  have qy : q.2-1/2 = 3*h*((cycle h q).1-2*h) - (cycle h q).2/2 := by
    simp only [cycle]
    linarith only [H.2, congrArg (fun t => t*q.2) H.2]
  have hd : (p.1+h)*(q.1+h) + (p.2-1/2)*(q.2-1/2) < 0 := by
    rw [qx, qy]
    linarith only [mul_neg_of_neg_of_pos h₁ (sub_pos.mpr hu), mul_nonneg h₂ hq.2,
      congrArg (fun t => t*(cycle h q).2) H.2]
  have hb := hp.1.2.2.1
  simp only [distB, sqDist, B] at hb ⊢
  linarith only [hd, hb, sq_nonneg (q.1+h), sq_nonneg (q.2-1/2)]

end Problems.DiskFive.Five
