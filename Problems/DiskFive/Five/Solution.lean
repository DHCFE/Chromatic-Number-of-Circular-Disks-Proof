import Problems.DiskFive.Five.Interfaces
import Mathlib.Analysis.Real.Sqrt

/-!
The original closed unit disk, with one total choice of colors for all
points simultaneously. Extending the coloring outside the disk is arbitrary.
-/
namespace Problems.DiskFive.Five

open Problems.DiskFive.Statement Problems.DiskFive.Lower

private theorem three_stable {h : ℝ} (H : Param h) (p : Point) :
    (Small (fun t => distA h (turn t p) < 1) ∨ Small (fun t => 1 < distA h (turn t p))) ∧
    (Small (fun t => distB h (turn t p) < 1) ∨ Small (fun t => 1 < distB h (turn t p))) ∧
    (Small (fun t => distC h (turn t p) < 1) ∨ Small (fun t => 1 < distC h (turn t p))) := by
  refine ⟨stable p (A h) ?_, stable p (B h) ?_, stable p (C h) ?_⟩
  all_goals simp only [A, B, C]; linarith only [H.2]

theorem stable_region {h : ℝ} (H : Param h) {p : Point} (hp : unitDisk p) :
    ∃ k : Fin 5, Small (fun t => region h k (turn t p)) := by
  obtain ⟨sa, sb, sc⟩ := three_stable H p
  rcases sa with a | a <;> rcases sb with b | b <;> rcases sc with c | c
  all_goals have hs := a.and (b.and c)
  · refine ⟨0, hs.imp ?_⟩
    intro t ht
    simpa [region, central] using ht
  · refine ⟨3, hs.imp ?_⟩
    rintro t ⟨ha, hb, hc⟩
    simp [region]
    left
    simp only [wide, cycle_A H, cycle_B H, cycle_C H]
    exact ⟨hc, ha, hb⟩
  · refine ⟨2, hs.imp ?_⟩
    rintro t ⟨ha, hb, hc⟩
    simp [region]
    left
    simp only [wide, cycle_A H, cycle_B H, cycle_C H]
    exact ⟨hb, hc, ha⟩
  · have ht : Small (fun t => tip h (turn t p)) :=
      hs.imp (fun t hh => ⟨turn_disk hp t, hh⟩)
    rcases split_tip ht with hl | hu
    · exact ⟨1, hl.imp (fun _ hh => by simpa [region] using hh)⟩
    · refine ⟨4, hu.imp ?_⟩
      intro t hh
      simp [region]
      exact Or.inl hh
  · refine ⟨1, hs.imp ?_⟩
    intro t ht
    simp [region]
    exact Or.inl ht
  · have ht : Small (fun t => tip h (turn t (cycle h p))) := by
      refine hs.imp ?_
      rintro t ⟨ha, hb, hc⟩
      simp only [tip, turn_cycle, cycle_A H, cycle_B H, cycle_C H]
      exact ⟨cycle_disk H (turn_disk hp t), hb, hc, ha⟩
    rcases split_tip ht with hl | hu
    · exact ⟨2, hl.imp (fun _ hh => by simpa [region, turn_cycle] using hh)⟩
    · refine ⟨4, hu.imp ?_⟩
      intro t hh
      simp [region]
      rw [turn_cycle] at hh
      exact Or.inr (Or.inl hh)
  · have ht : Small (fun t => tip h (turn t (cycle h (cycle h p)))) := by
      refine hs.imp ?_
      rintro t ⟨ha, hb, hc⟩
      simp only [tip, turn_cycle, cycle_A H, cycle_B H, cycle_C H]
      exact ⟨cycle_disk H (cycle_disk H (turn_disk hp t)), hc, ha, hb⟩
    rcases split_tip ht with hl | hu
    · exact ⟨3, hl.imp (fun _ hh => by simpa [region, turn_cycle] using hh)⟩
    · refine ⟨4, hu.imp ?_⟩
      intro t hh
      simp [region]
      rw [turn_cycle, turn_cycle] at hh
      exact Or.inr (Or.inr hh)
  · obtain ⟨t, ha, hb, hc⟩ := hs.exists_param
    rcases cover_unit H (turn_disk hp t) with hua | hub | huc
    · exact False.elim (ha.not_ge hua.le)
    · exact False.elim (hb.not_ge hub.le)
    · exact False.elim (hc.not_ge huc.le)

private theorem centered {h : ℝ} (H : Param h) :
    ∃ color : Point → Fin 5, ∀ p q : Point, unitDisk p → unitDisk q →
      sqDist p q = 1 → color p ≠ color q := by
  have has_color : ∀ p : Point, ∃ k : Fin 5,
      unitDisk p → Small (fun t => region h k (turn t p)) := by
    intro p
    by_cases hp : unitDisk p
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

theorem UnitClosed : Problems.DiskFive.Five.Statement.UnitClosed := by
  intro o
  have hpos : (0:ℝ) < 1/12 := by linarith
  have H : Param (Real.sqrt (1/12)) := ⟨Real.sqrt_pos.mpr hpos, Real.sq_sqrt hpos.le⟩
  obtain ⟨color, good⟩ := centered H
  refine ⟨fun p => color (localPoint o p), ?_⟩
  intro p q hp hq hunit
  apply good
  · exact hp
  · exact hq
  · simp only [sqDist, localPoint] at hunit ⊢
    linarith only [hunit]

theorem FiniteUpper : Problems.DiskFive.Five.Statement.FiniteUpper := by
  rintro n p ⟨o, r, hr, hr', hfit⟩
  obtain ⟨color, good⟩ := UnitClosed o
  have hle : r^2 ≤ 1 := by nlinarith only [hr, hr']
  exact ⟨fun i => color (p i), fun i j =>
    good _ _ ((hfit i).trans hle) ((hfit j).trans hle)⟩

end Problems.DiskFive.Five
