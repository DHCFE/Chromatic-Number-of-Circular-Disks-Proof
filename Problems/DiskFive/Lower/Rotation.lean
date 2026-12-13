import Problems.DiskFive.Lower.Base

/-!
A rationally parametrized rotation removes all boundary ties.
For each individual point the three predicates stabilize for small t > 0.
The two endpoints of a given edge can thus use a common rotation.
-/

namespace Problems.DiskFive.Lower

open Problems.DiskFive.Statement

/-- A property valid for all sufficiently small positive parameters. -/
def Small (P : ℝ → Prop) : Prop := ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, 0 < t → t < d → P t

theorem Small.and {P Q : ℝ → Prop} (hp : Small P) (hq : Small Q) :
    Small (fun t => P t ∧ Q t) := by
  obtain ⟨a, ha, pa⟩ := hp
  obtain ⟨b, hb, pb⟩ := hq
  exact ⟨min a b, lt_min ha hb, fun t ht h =>
    ⟨pa t ht (lt_min_iff.mp h).1, pb t ht (lt_min_iff.mp h).2⟩⟩

theorem Small.imp {P Q : ℝ → Prop} (hp : Small P) (h : ∀ t, P t → Q t) :
    Small Q := by
  obtain ⟨a, ha, pa⟩ := hp
  exact ⟨a, ha, fun t ht h' => h t (pa t ht h')⟩

theorem Small.exists_param {P : ℝ → Prop} (hp : Small P) : ∃ t, P t := by
  obtain ⟨a, ha, pa⟩ := hp
  exact ⟨a/2, pa (a/2) (by linarith only [ha]) (by linarith only [ha])⟩

private theorem quad_pos {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    Small (fun t => 0 < a + t*b + t^2*c) := by
  let M := b^2+c^2+2
  have hm : 0 < M := by dsimp [M]; linarith only [sq_nonneg b, sq_nonneg c]
  refine ⟨min 1 (a/M), lt_min zero_lt_one (div_pos ha hm), ?_⟩
  intro t ht h
  obtain ⟨ht1, htm⟩ := lt_min_iff.mp h
  have ha' := (lt_div_iff₀ hm).mp htm
  have hb : 0 < b^2+1+b := by linarith only [sq_nonneg (b+1/2)]
  have hc : 0 < c^2+1+c := by linarith only [sq_nonneg (c+1/2)]
  have hc' : 0 < c^2+1 := by linarith only [sq_nonneg c]
  have hh : 0 < c^2+1+t*c := by
    linarith only [mul_pos (sub_pos.mpr ht1) hc', mul_pos ht hc]
  dsimp only [M] at ha'
  linarith only [ha', mul_pos ht hb, mul_pos ht hh]

private theorem leading_pos {a b c : ℝ}
    (h : 0 < a ∨ (a = 0 ∧ 0 < b) ∨ (a = 0 ∧ b = 0 ∧ 0 < c)) :
    Small (fun t => 0 < a + t*b + t^2*c) := by
  rcases h with ha | ⟨rfl, hb⟩ | ⟨rfl, rfl, hc⟩
  · exact quad_pos ha b c
  · obtain ⟨d, hd, h⟩ := quad_pos hb c 0
    refine ⟨d, hd, fun t ht ht' => ?_⟩
    linarith only [mul_pos ht (h t ht ht')]
  · refine ⟨1, zero_lt_one, fun t ht _ => ?_⟩
    linarith only [mul_pos (mul_pos ht ht) hc]

private theorem quad_sign (a b c : ℝ) (hne : a = 0 → b = 0 → c = 0 → False) :
    Small (fun t => 0 < a + t*b + t^2*c) ∨
    Small (fun t => a + t*b + t^2*c < 0) := by
  by_cases hp : 0 < a ∨ (a = 0 ∧ 0 < b) ∨ (a = 0 ∧ b = 0 ∧ 0 < c)
  · exact Or.inl (leading_pos hp)
  have hn : 0 < -a ∨ (-a = 0 ∧ 0 < -b) ∨ (-a = 0 ∧ -b = 0 ∧ 0 < -c) := by
    rcases lt_trichotomy a 0 with ha | ha | ha
    · exact Or.inl (neg_pos.mpr ha)
    · rcases lt_trichotomy b 0 with hb | hb | hb
      · exact Or.inr (Or.inl ⟨neg_eq_zero.mpr ha, neg_pos.mpr hb⟩)
      · rcases lt_trichotomy c 0 with hc | hc | hc
        · exact Or.inr (Or.inr ⟨neg_eq_zero.mpr ha, neg_eq_zero.mpr hb, neg_pos.mpr hc⟩)
        · exact False.elim (hne ha hb hc)
        · exact False.elim (hp (Or.inr (Or.inr ⟨ha, hb, hc⟩)))
      · exact False.elim (hp (Or.inr (Or.inl ⟨ha, hb⟩)))
    · exact False.elim (hp (Or.inl ha))
  right
  exact (leading_pos hn).imp (fun t ht => by linarith only [ht])

noncomputable section

private def cs (t : ℝ) : ℝ := (1-t^2)/(1+t^2)
private def sn (t : ℝ) : ℝ := (2*t)/(1+t^2)

def turn (t : ℝ) (p : Point) : Point :=
  (cs t*p.1-sn t*p.2, sn t*p.1+cs t*p.2)

private theorem den (t : ℝ) : 0 < 1+t^2 := by linarith only [sq_nonneg t]

private theorem cs_den (t : ℝ) : cs t*(1+t^2) = 1-t^2 :=
  div_mul_cancel₀ _ (den t).ne'

private theorem sn_den (t : ℝ) : sn t*(1+t^2) = 2*t :=
  div_mul_cancel₀ _ (den t).ne'

private theorem unit_cs (t : ℝ) : (cs t)^2+(sn t)^2 = 1 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 (den t).ne')
  rw [add_mul, ← mul_pow, ← mul_pow, cs_den, sn_den]
  ring

theorem turn_dist (t : ℝ) (p q : Point) :
    sqDist (turn t p) (turn t q) = sqDist p q := by
  simp only [sqDist, turn]
  linarith only [congrArg (fun z => z*((p.1-q.1)^2 + (p.2-q.2)^2)) (unit_cs t)]

theorem turn_norm (t : ℝ) (p : Point) :
    (turn t p).1^2 + (turn t p).2^2 = p.1^2+p.2^2 := by
  have hd := turn_dist t p (0,0)
  simpa only [sqDist, turn, mul_zero, zero_add, sub_zero] using hd

theorem turn_inside {h : ℝ} {p : Point} (hp : inside h p) (t : ℝ) :
    inside h (turn t p) := by
  unfold inside
  rw [turn_norm]
  exact hp

private def c0 (p q : Point) : ℝ := p.1^2+p.2^2+q.1^2+q.2^2-1-2*(p.1*q.1+p.2*q.2)
private def c1 (p q : Point) : ℝ := 4*(p.2*q.1-p.1*q.2)
private def c2 (p q : Point) : ℝ := p.1^2+p.2^2+q.1^2+q.2^2-1+2*(p.1*q.1+p.2*q.2)

private theorem turn_quad (p q : Point) (t : ℝ) :
    (sqDist (turn t p) q - 1)*(1+t^2) = c0 p q + t*c1 p q + t^2*c2 p q := by
  have hn := congrArg (fun z => z*(1+t^2)) (turn_norm t p)
  simp only [sqDist, turn, c0, c1, c2] at hn ⊢
  linarith only [hn, congrArg (fun z => z*(p.1*q.1+p.2*q.2)) (cs_den t),
    congrArg (fun z => z*(p.2*q.1-p.1*q.2)) (sn_den t)]

private theorem quad_ne (p q : Point) (hq : q.1^2+q.2^2 = 1/3)
    (h0 : c0 p q = 0) (h1 : c1 p q = 0) (h2 : c2 p q = 0) : False := by
  unfold c0 at h0
  unfold c1 at h1
  unfold c2 at h2
  have hp : p.1^2+p.2^2 = 2/3 := by linarith only [hq, h0, h2]
  have hd : p.1*q.1+p.2*q.2 = 0 := by linarith only [h0, h2]
  have he : p.2*q.1-p.1*q.2 = 0 := by linarith only [h1]
  have hi : (p.1^2+p.2^2)*(q.1^2+q.2^2) =
      (p.1*q.1+p.2*q.2)^2 + (p.2*q.1-p.1*q.2)^2 := by ring
  rw [hp, hq, hd, he] at hi
  linarith only [hi]

theorem stable (p q : Point) (hq : q.1^2+q.2^2 = 1/3) :
    Small (fun t => sqDist (turn t p) q < 1) ∨
    Small (fun t => 1 < sqDist (turn t p) q) := by
  rcases quad_sign _ _ _ (quad_ne p q hq) with hpos | hneg
  · right
    apply hpos.imp
    intro t ht
    rw [← turn_quad] at ht
    exact sub_pos.mp (pos_of_mul_pos_left ht (den t).le)
  · left
    apply hneg.imp
    intro t ht
    rw [← turn_quad] at ht
    by_contra h
    exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (den t).le)) ht

end
end Problems.DiskFive.Lower
