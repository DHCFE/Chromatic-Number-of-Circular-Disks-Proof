import Problems.DiskFive.Five.Geometry
import Problems.DiskFive.Lower.Rotation

/-! Boundary rules and separation of all five color classes. -/
namespace Problems.DiskFive.Five

open Problems.DiskFive.Statement Problems.DiskFive.Lower

def fifth (h : ℝ) (p : Point) : Prop :=
  extra h p ∨ extra h (cycle h p) ∨ extra h (cycle h (cycle h p))

private theorem fifth_cycle {h : ℝ} (H : Param h) {p : Point} (hp : fifth h p) :
    fifth h (cycle h p) := by
  unfold fifth
  rw [cycle_thrice H]
  rcases hp with hp | hp | hp
  · exact Or.inr (Or.inr hp)
  · exact Or.inl hp
  · exact Or.inr (Or.inl hp)

private theorem extra_fifth {h : ℝ} (H : Param h) {p q : Point}
    (hp : extra h p) (hq : fifth h q) : sqDist p q ≠ 1 := by
  rcases hq with hq | hq | hq
  · exact (extra_dist H hp hq).ne
  · exact (adjacent_extra H hp hq).ne'
  · rw [dist_symm, ← cycle_dist H, ← cycle_dist H]
    exact (adjacent_extra H hq (by rw [cycle_thrice H]; exact hp)).ne'

theorem fifth_dist {h : ℝ} (H : Param h) {p q : Point}
    (hp : fifth h p) (hq : fifth h q) : sqDist p q ≠ 1 := by
  rcases hp with hp | hp | hp
  · exact extra_fifth H hp hq
  · rw [← cycle_dist H]
    exact extra_fifth H hp (fifth_cycle H hq)
  · rw [← cycle_dist H, ← cycle_dist H]
    exact extra_fifth H hp (fifth_cycle H (fifth_cycle H hq))

def region (h : ℝ) (k : Fin 5) (p : Point) : Prop :=
  if k = 0 then central h p
  else if k = 1 then mainPatch h p
  else if k = 2 then mainPatch h (cycle h p)
  else if k = 3 then mainPatch h (cycle h (cycle h p))
  else fifth h p

theorem region_dist {h : ℝ} (H : Param h) {k : Fin 5} {p q : Point}
    (hp : region h k p) (hq : region h k q) : sqDist p q ≠ 1 := by
  by_cases h0 : k = 0
  · simp only [region, if_pos h0] at hp hq
    exact (central_dist H hp hq).ne
  by_cases h1 : k = 1
  · simp only [region, if_neg h0, if_pos h1] at hp hq
    exact main_dist H hp hq
  by_cases h2 : k = 2
  · simp only [region, if_neg h0, if_neg h1, if_pos h2] at hp hq
    rw [← cycle_dist H]
    exact main_dist H hp hq
  by_cases h3 : k = 3
  · simp only [region, if_neg h0, if_neg h1, if_neg h2, if_pos h3] at hp hq
    rw [← cycle_dist H, ← cycle_dist H]
    exact main_dist H hp hq
  simp only [region, if_neg h0, if_neg h1, if_neg h2, if_neg h3] at hp hq
  exact fifth_dist H hp hq

private theorem positive_turn {x y : ℝ} (hy : 0 < y) :
    Small (fun t => 0 ≤ 2*t*x + (1-t^2)*y) := by
  let M := x^2 + y + 1
  have hm : 0 < M := by dsimp [M]; linarith only [sq_nonneg x, hy]
  refine ⟨min 1 (y/M), lt_min zero_lt_one (div_pos hy hm), ?_⟩
  intro t ht h
  obtain ⟨ht1, htm⟩ := lt_min_iff.mp h
  have ha := (lt_div_iff₀ hm).mp htm
  dsimp [M] at ha
  linarith only [ha, mul_nonneg ht.le (sq_nonneg (x+1)),
    mul_pos (mul_pos ht (sub_pos.mpr ht1)) hy]

private theorem stable_height (p : Point) :
    Small (fun t => (turn t p).2 ≤ 0) ∨ Small (fun t => 0 ≤ (turn t p).2) := by
  have hd (t : ℝ) : 0 < 1+t^2 := by linarith only [sq_nonneg t]
  have he (t : ℝ) : (turn t p).2 * (1+t^2) = 2*t*p.1 + (1-t^2)*p.2 := by
    change ((2*t)/(1+t^2)*p.1+(1-t^2)/(1+t^2)*p.2)*(1+t^2) = _
    rw [add_mul, mul_right_comm _ p.1, mul_right_comm _ p.2,
      div_mul_cancel₀ _ (hd t).ne', div_mul_cancel₀ _ (hd t).ne']
  rcases lt_trichotomy p.2 0 with hy | hy | hy
  · left
    refine (positive_turn (x := -p.1) (neg_pos.mpr hy)).imp ?_
    intro t ht
    by_contra bad
    linarith only [he t, ht, mul_pos (lt_of_not_ge bad) (hd t)]
  · rcases le_total p.1 0 with hx | hx
    · left
      refine ⟨1, zero_lt_one, ?_⟩
      intro t ht _
      by_contra bad
      have h := he t
      rw [hy] at h
      linarith only [h, mul_nonpos_of_nonneg_of_nonpos ht.le hx, mul_pos (lt_of_not_ge bad) (hd t)]
    · right
      refine ⟨1, zero_lt_one, ?_⟩
      intro t ht _
      by_contra bad
      have h := he t
      rw [hy] at h
      linarith only [h, mul_nonneg ht.le hx, mul_neg_of_neg_of_pos (lt_of_not_ge bad) (hd t)]
  · right
    refine (positive_turn (x := p.1) hy).imp ?_
    intro t ht
    by_contra bad
    linarith only [he t, ht, mul_neg_of_neg_of_pos (lt_of_not_ge bad) (hd t)]

theorem split_tip {h : ℝ} {p : Point} (hs : Small (fun t => tip h (turn t p))) :
    Small (fun t => mainPatch h (turn t p)) ∨ Small (fun t => extra h (turn t p)) := by
  rcases stable_height p with hl | hu
  · exact Or.inl ((hs.and hl).imp (fun _ ht => Or.inr ht))
  · exact Or.inr (hs.and hu)

theorem turn_cycle (h t : ℝ) (p : Point) : turn t (cycle h p) = cycle h (turn t p) := by
  apply Prod.ext <;> simp only [cycle, turn] <;> ring

theorem turn_disk {p : Point} (hp : unitDisk p) (t : ℝ) : unitDisk (turn t p) := by
  unfold unitDisk
  rw [turn_norm]
  exact hp

end Problems.DiskFive.Five
