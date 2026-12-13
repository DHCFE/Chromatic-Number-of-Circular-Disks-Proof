import Problems.DiskFive.Lower.Statement
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A coordinate model of the Polymath 2021 four-color disk, Fig. 8.
Throughout, h = 1/(2√3). The quantities distA, distB, distC are squared.
-/

namespace Problems.DiskFive.Lower

open Problems.DiskFive.Statement

noncomputable section

def Param (h : ℝ) : Prop := 0 < h ∧ h^2 = 1/12

def inside (h : ℝ) (p : Point) : Prop := p.1^2 + p.2^2 ≤ 4/3 - 2*h

def A (h : ℝ) : Point := (2*h, 0)
def B (h : ℝ) : Point := (-h, 1/2)
def C (h : ℝ) : Point := (-h, -1/2)

def distA (h : ℝ) (p : Point) : ℝ := sqDist p (A h)
def distB (h : ℝ) (p : Point) : ℝ := sqDist p (B h)
def distC (h : ℝ) (p : Point) : ℝ := sqDist p (C h)

def central (h : ℝ) (p : Point) : Prop :=
  distA h p < 1 ∧ distB h p < 1 ∧ distC h p < 1
def wide (h : ℝ) (p : Point) : Prop :=
  1 < distA h p ∧ distB h p < 1 ∧ distC h p < 1
def narrow (h : ℝ) (p : Point) : Prop :=
  inside h p ∧ distA h p < 1 ∧ 1 < distB h p ∧ 1 < distC h p
def wing (h : ℝ) (p : Point) : Prop := wide h p ∨ narrow h p

/-- 120 degrees clockwise. -/
def cycle (h : ℝ) (p : Point) : Point :=
  (-p.1/2 + 3*h*p.2, -3*h*p.1 - p.2/2)

theorem h_bounds {h : ℝ} (H : Param h) : 17/60 < h ∧ h < 3/10 := by
  obtain ⟨hp, hs⟩ := H
  constructor <;> nlinarith only [hp, hs]

theorem dist_symm (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  ring

theorem cycle_dist {h : ℝ} (H : Param h) (p q : Point) :
    sqDist (cycle h p) (cycle h q) = sqDist p q := by
  simp only [sqDist, cycle]
  linarith only [congrArg (fun t => t * (p.1-q.1)^2) H.2,
    congrArg (fun t => t * (p.2-q.2)^2) H.2]

theorem cycle_inside {h : ℝ} (H : Param h) {p : Point} (hp : inside h p) :
    inside h (cycle h p) := by
  have he := cycle_dist H p (0, 0)
  simp only [sqDist, cycle, sub_zero, mul_zero, zero_div, neg_zero, zero_add] at he
  unfold inside at hp ⊢
  simp only [cycle]
  linarith only [he, hp]

theorem cycle_A {h : ℝ} (H : Param h) (p : Point) :
    distA h (cycle h p) = distB h p := by
  have hb : cycle h (B h) = A h := by
    apply Prod.ext <;> simp only [cycle, A, B] <;> linarith only [H.2]
  unfold distA distB
  rw [← hb, cycle_dist H]

theorem cycle_B {h : ℝ} (H : Param h) (p : Point) :
    distB h (cycle h p) = distC h p := by
  have hc : cycle h (C h) = B h := by
    apply Prod.ext <;> simp only [cycle, B, C] <;> linarith only [H.2]
  unfold distB distC
  rw [← hc, cycle_dist H]

theorem cycle_C {h : ℝ} (H : Param h) (p : Point) :
    distC h (cycle h p) = distA h p := by
  have ha : cycle h (A h) = C h := by
    apply Prod.ext <;> simp only [cycle, A, C] <;> linarith only [H.2]
  unfold distC distA
  rw [← ha, cycle_dist H]

/-- The three open unit disks cover the whole closed disk. -/
theorem cover {h : ℝ} (H : Param h) {p : Point} (hp : inside h p) :
    distA h p < 1 ∨ distB h p < 1 ∨ distC h p < 1 := by
  by_contra Hneg
  have a := le_of_not_gt (fun ha => Hneg (Or.inl ha))
  have b := le_of_not_gt (fun hb => Hneg (Or.inr (Or.inl hb)))
  have c := le_of_not_gt (fun hc => Hneg (Or.inr (Or.inr hc)))
  simp only [distA, distB, distC, sqDist, A, B, C, inside] at a b c hp
  have ha : 0 ≤ 1/10 - 4*h*p.1 := by linarith only [a, hp, H.2, (h_bounds H).1]
  have hb : 0 ≤ 1/10 + 2*h*p.1 - p.2 := by linarith only [b, hp, H.2, (h_bounds H).1]
  have hc : 0 ≤ 1/10 + 2*h*p.1 + p.2 := by linarith only [c, hp, H.2, (h_bounds H).1]
  linarith only [a, b, c, H.2, mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg hc ha,
    congrArg (fun t => t*p.1^2) H.2]

end
end Problems.DiskFive.Lower
