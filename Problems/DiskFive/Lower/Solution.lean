import Problems.DiskFive.Lower.Patches
import Problems.DiskFive.Lower.Rotation

/-!
A proper four-coloring of the critical closed disk. The labeling works for
the entire disk with no exceptions for the three circular interfaces.
-/

namespace Problems.DiskFive.Lower

open Problems.DiskFive.Statement

def Region (h : ℝ) (k : Fin 4) (p : Point) : Prop :=
  if k = 0 then central h p
  else if k = 1 then wing h p
  else if k = 2 then wing h (cycle h p)
  else wing h (cycle h (cycle h p))

private theorem region_dist {h : ℝ} (H : Param h) {k : Fin 4} {p q : Point}
    (hp : Region h k p) (hq : Region h k q) : sqDist p q ≠ 1 := by
  by_cases h0 : k = 0
  · simp only [Region, if_pos h0] at hp hq
    exact (central_dist H hp hq).ne
  by_cases h1 : k = 1
  · simp only [Region, if_neg h0, if_pos h1] at hp hq
    exact wing_dist H hp hq
  by_cases h2 : k = 2
  · simp only [Region, if_neg h0, if_neg h1, if_pos h2] at hp hq
    rw [← cycle_dist H]
    exact wing_dist H hp hq
  simp only [Region, if_neg h0, if_neg h1, if_neg h2] at hp hq
  rw [← cycle_dist H, ← cycle_dist H]
  exact wing_dist H hp hq

private theorem three_stable {h : ℝ} (H : Param h) (p : Point) :
    (Small (fun t => distA h (turn t p) < 1) ∨ Small (fun t => 1 < distA h (turn t p))) ∧
    (Small (fun t => distB h (turn t p) < 1) ∨ Small (fun t => 1 < distB h (turn t p))) ∧
    (Small (fun t => distC h (turn t p) < 1) ∨ Small (fun t => 1 < distC h (turn t p))) := by
  refine ⟨stable p (A h) ?_, stable p (B h) ?_, stable p (C h) ?_⟩
  all_goals simp only [A, B, C]; linarith only [H.2]

theorem stable_region {h : ℝ} (H : Param h) {p : Point} (hp : inside h p) :
    ∃ k : Fin 4, Small (fun t => Region h k (turn t p)) := by
  obtain ⟨sa, sb, sc⟩ := three_stable H p
  rcases sa with a | a <;> rcases sb with b | b <;> rcases sc with c | c
  all_goals have hs := a.and (b.and c)
  · refine ⟨0, hs.imp ?_⟩
    intro t ht
    simpa [Region, central] using ht
  · refine ⟨3, hs.imp ?_⟩
    rintro t ⟨ha, hb, hc⟩
    simp [Region]
    left
    simp only [wide, cycle_A H, cycle_B H, cycle_C H]
    exact ⟨hc, ha, hb⟩
  · refine ⟨2, hs.imp ?_⟩
    rintro t ⟨ha, hb, hc⟩
    simp [Region]
    left
    simp only [wide, cycle_A H, cycle_B H, cycle_C H]
    exact ⟨hb, hc, ha⟩
  · refine ⟨1, hs.imp ?_⟩
    rintro t ⟨ha, hb, hc⟩
    simp [Region]
    exact Or.inr ⟨turn_inside hp t, ha, hb, hc⟩
  · refine ⟨1, hs.imp ?_⟩
    intro t ht
    simp [Region]
    exact Or.inl ht
  · refine ⟨2, hs.imp ?_⟩
    rintro t ⟨ha, hb, hc⟩
    simp [Region]
    right
    simp only [narrow, cycle_A H, cycle_B H, cycle_C H]
    exact ⟨cycle_inside H (turn_inside hp t), hb, hc, ha⟩
  · refine ⟨3, hs.imp ?_⟩
    rintro t ⟨ha, hb, hc⟩
    simp [Region]
    right
    simp only [narrow, cycle_A H, cycle_B H, cycle_C H]
    exact ⟨cycle_inside H (cycle_inside H (turn_inside hp t)), hc, ha, hb⟩
  · obtain ⟨t, ha, hb, hc⟩ := hs.exists_param
    rcases cover H (turn_inside hp t) with hua | hub | huc
    · exact False.elim (ha.not_ge hua.le)
    · exact False.elim (hb.not_ge hub.le)
    · exact False.elim (hc.not_ge huc.le)

private theorem centered {h : ℝ} (H : Param h) :
    ∃ color : Point → Fin 4, ∀ p q : Point, inside h p → inside h q →
      sqDist p q = 1 → color p ≠ color q := by
  have has_color : ∀ p : Point, ∃ k : Fin 4,
      inside h p → Small (fun t => Region h k (turn t p)) := by
    intro p
    by_cases hp : inside h p
    · obtain ⟨k, hk⟩ := stable_region H hp
      exact ⟨k, fun _ => hk⟩
    exact ⟨0, fun h => False.elim (hp h)⟩
  refine ⟨fun p => Classical.choose (has_color p), ?_⟩
  intro p q hp hq hunit he
  have hap := Classical.choose_spec (has_color p) hp
  have haq := Classical.choose_spec (has_color q) hq
  change Classical.choose (has_color p) = Classical.choose (has_color q) at he
  rw [he] at hap
  obtain ⟨t, htp, htq⟩ := (hap.and haq).exists_param
  exact region_dist H htp htq ((turn_dist t p q).trans hunit)

private noncomputable def localPoint (o p : Point) : Point := (p.1-o.1, p.2-o.2)

theorem CriticalClosed : Statement.CriticalClosed := by
  intro s hpos hs o
  have H : Param (s/2) := ⟨by linarith only [hpos], by linarith only [hs]⟩
  obtain ⟨color, good⟩ := centered H
  refine ⟨fun p => color (localPoint o p), ?_⟩
  intro p q hp hq hunit
  apply good
  · simp only [inside, localPoint, sqDist] at hp ⊢
    linarith only [hp]
  · simp only [inside, localPoint, sqDist] at hq ⊢
    linarith only [hq]
  · simp only [sqDist, localPoint] at hunit ⊢
    linarith only [hunit]

theorem FiniteLower : Statement.FiniteLower := by
  intro s hpos hs n p o hp hbad
  obtain ⟨color, good⟩ := CriticalClosed s hpos hs o
  obtain ⟨i, j, hunit, he⟩ := hbad (fun i => color (p i))
  exact good (p i) (p j) (hp i) (hp j) hunit he

end Problems.DiskFive.Lower
