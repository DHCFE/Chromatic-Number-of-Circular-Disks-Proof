import Problems.DiskFive.Lower.Rotation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
Borel boundary selection for finitely many patches. A label is eligible
if it applies along the entire tail of the rational rotations t = 1/(n+1).
The eligibility tests are countable unions of countable intersections.
Choosing from the resulting finite bit vector is Borel.
-/
namespace Problems.DiskFive.Lower.BorelCore

open Problems.DiskFive.Statement

variable {k : ℕ}

private noncomputable def step (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

def Eligible (F : Fin k → Point → Prop) (i : Fin k) (p : Point) : Prop :=
  ∃ n : ℕ, ∀ m : ℕ, n ≤ m → F i (turn (step m) p)

private theorem step_continuous (m : ℕ) : Continuous (turn (step m)) := by
  unfold turn
  fun_prop

private theorem eligible_measurable (F : Fin k → Point → Prop)
    (hF : ∀ i, MeasurableSet {p | F i p}) (i : Fin k) :
    MeasurableSet {p | Eligible F i p} := by
  unfold Eligible
  simp only [Set.ofPred_exists, Set.ofPred_forall]
  refine MeasurableSet.iUnion (fun n => MeasurableSet.iInter (fun m => ?_))
  exact MeasurableSet.iInter (fun _ => (hF i).preimage (step_continuous m).measurable)

private theorem small_eligible {F : Fin k → Point → Prop} {i : Fin k} {p : Point}
    (hs : Small (fun t => F i (turn t p))) : Eligible F i p := by
  obtain ⟨d, hd, h⟩ := hs
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
  refine ⟨n, ?_⟩
  intro m hm
  have hmn : (n:ℝ) ≤ m := by exact_mod_cast hm
  have ht : (0:ℝ) < n + 1 := by positivity
  apply h
  · unfold step
    positivity
  · exact lt_of_le_of_lt (one_div_le_one_div_of_le ht (add_le_add_left hmn 1)) hn

private noncomputable def flags (F : Fin k → Point → Prop) (p : Point) (i : Fin k) : Fin 2 :=
  by classical exact if Eligible F i p then 1 else 0

private noncomputable def select [NeZero k] (a : Fin k → Fin 2) : Fin k := by
  classical
  exact if h : ∃ i, a i = 1 then Classical.choose h else 0

private theorem selected [NeZero k] {F : Fin k → Point → Prop} {p : Point}
    (hp : ∃ i, Small (fun t => F i (turn t p))) :
    Eligible F (select (flags F p)) p := by
  classical
  obtain ⟨i, hi⟩ := hp
  have hb : ∃ i, flags F p i = 1 :=
    ⟨i, by simp [flags, small_eligible hi]⟩
  have h : flags F p (select (flags F p)) = 1 := by
    rw [select, dif_pos hb]
    exact Classical.choose_spec hb
  simpa [flags] using h

theorem color [NeZero k] (D : Point → Prop) (F : Fin k → Point → Prop)
    (hF : ∀ i, MeasurableSet {p | F i p})
    (hs : ∀ p, D p → ∃ i, Small (fun t => F i (turn t p)))
    (hp : ∀ i p q, F i p → F i q → sqDist p q ≠ 1) :
    ∃ c : Point → Fin k, Measurable c ∧
      ∀ p q, D p → D q → sqDist p q = 1 → c p ≠ c q := by
  classical
  have hm : Measurable (flags F) := by
    refine measurable_pi_lambda _ (fun i => ?_)
    exact Measurable.ite (eligible_measurable F hF i) measurable_const measurable_const
  refine ⟨select ∘ flags F, (measurable_of_finite select).comp hm, ?_⟩
  intro p q hdp hdq he heq
  have h₁ := selected (hs p hdp)
  have h₂ := selected (hs q hdq)
  change select (flags F p) = select (flags F q) at heq
  rw [heq] at h₁
  obtain ⟨n, hn⟩ := h₁
  obtain ⟨m, hm'⟩ := h₂
  exact hp _ _ _ (hn (max n m) (le_max_left _ _)) (hm' _ (le_max_right _ _))
    ((turn_dist _ p q).trans he)

noncomputable def xy (o z : ℂ) : Point := ((z-o).re, (z-o).im)

theorem shift_distance (o z w : ℂ) : sqDist (xy o z) (xy o w) = ‖z-w‖^2 := by
  simp only [xy, sqDist, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

theorem lift (R : ℝ) (D : Point → Prop)
    (hi : ∀ p : Point, p.1^2 + p.2^2 ≤ R^2 → D p)
    (h : ∃ c : Point → Fin k, Measurable c ∧
      ∀ p q, D p → D q → sqDist p q = 1 → c p ≠ c q)
    (o : ℂ) : ∃ d : ℂ → Fin k, Measurable d ∧
      ∀ z w, ‖z-o‖ ≤ R → ‖w-o‖ ≤ R → ‖z-w‖ = 1 → d z ≠ d w := by
  obtain ⟨c, hc, hp⟩ := h
  have hxy : Continuous (xy o) := by unfold xy; fun_prop
  have hin (z : ℂ) (hz : ‖z-o‖ ≤ R) : D (xy o z) := by
    apply hi
    have hsq := pow_le_pow_left₀ (norm_nonneg (z-o)) hz 2
    simp only [xy, Complex.sq_norm, Complex.normSq_apply] at hsq ⊢
    linarith only [hsq]
  refine ⟨c ∘ xy o, hc.comp hxy.measurable, ?_⟩
  intro z w hz hw he
  exact hp _ _ (hin z hz) (hin w hw) (by rw [shift_distance, he, one_pow])

end Problems.DiskFive.Lower.BorelCore
