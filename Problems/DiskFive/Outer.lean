import Problems.DiskFive.Annulus
import Problems.DiskFive.BandStatement

/-!
The outer labels need no trigonometric midpoints. In 4n columns, if equal
labels are always within n−2 cyclic steps of one another, each whole label can
be lifted into an interval of n−2 steps. Its first column can be used as its
representative. Consecutive representatives then differ by less than n steps.
-/
namespace Problems.DiskFive.Outer

open Problems.DiskFive.AnnulusStatement Problems.DiskFive.BandStatement

/-- In a linear ordering, a cyclic cluster can split at most once. If it
splits, the first point in its high part is a valid cyclic beginning. -/
private theorem first_column {n : ℕ} (R : ℕ → ℕ) (h : Clustered n R) (a : ℕ) :
    ∃ k : ℕ, k ≤ 4*n ∧ ∀ j, j ≤ 4*n → R j = a →
      (k ≤ j ∧ j + 2 ≤ k + n) ∨ (k ≤ j + 4*n ∧ j + 4*n + 2 ≤ k + n) := by
  classical
  by_cases he : ∃ i, i ≤ 4*n ∧ R i = a
  · let i := Nat.find he
    obtain ⟨hi, hai⟩ : i ≤ 4*n ∧ R i = a := Nat.find_spec he
    have hmin : ∀ j, j ≤ 4*n → R j = a → i ≤ j :=
      fun _ hj haj => Nat.find_min' he ⟨hj, haj⟩
    by_cases hh : ∃ b, b ≤ 4*n ∧ R b = a ∧ i + 3*n + 2 ≤ b
    · let b := Nat.find hh
      obtain ⟨hb, hab, hfar⟩ : b ≤ 4*n ∧ R b = a ∧ i + 3*n + 2 ≤ b :=
        Nat.find_spec hh
      refine ⟨b, hb, ?_⟩
      intro j hj haj
      rcases h i j (hmin j hj haj) hj (hai.trans haj.symm) with hlow | hhigh
      · have hjb : j ≤ b := by omega
        have hsep := h j b hjb hb (haj.trans hab.symm)
        right
        omega
      · have hbj : b ≤ j := Nat.find_min' hh ⟨hj, haj, hhigh⟩
        left
        omega
    · refine ⟨i, hi, ?_⟩
      intro j hj haj
      have hij := hmin j hj haj
      rcases h i j hij hj (hai.trans haj.symm) with hlow | hhigh
      · exact Or.inl ⟨hij, hlow⟩
      · exact (hh ⟨j, hj, haj, hhigh⟩).elim
  · exact ⟨0, Nat.zero_le _, fun j hj haj => (he ⟨j, hj, haj⟩).elim⟩

/-- A one-sided lift, in column units. -/
private theorem lifted_columns {n : ℕ} (R : ℕ → ℕ) (h : Clustered n R) :
    ∃ (k : ℕ → ℕ) (y : ℕ → ℝ),
      (∀ a, k a ≤ 4*n) ∧
      ∀ j, j ≤ 4*n → (y j = (k (R j) : ℝ) ∨ y j = (k (R j) : ℝ) - 4*n) ∧
        y j ≤ (j : ℝ) ∧ (j : ℝ) + 2 ≤ y j + n := by
  classical
  let k := fun a => Classical.choose (first_column R h a)
  have hk := fun a => Classical.choose_spec (first_column R h a)
  let y := fun j => if k (R j) ≤ j then (k (R j) : ℝ) else (k (R j) : ℝ) - 4*n
  refine ⟨k, y, fun a => (hk a).1, ?_⟩
  intro j hj
  have hstep : (k (R j) ≤ j ∧ j + 2 ≤ k (R j) + n) ∨
      (k (R j) ≤ j + 4*n ∧ j + 4*n + 2 ≤ k (R j) + n) := (hk (R j)).2 j hj rfl
  rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have he : y j = (k (R j) : ℝ) := if_pos h1
    refine ⟨Or.inl he, ?_, ?_⟩
    · rw [he]
      exact_mod_cast h1
    · rw [he]
      exact_mod_cast h2
  · have hn : ¬ k (R j) ≤ j := by omega
    have he : y j = (k (R j) : ℝ) - 4*n := if_neg hn
    have h1' : (k (R j) : ℝ) ≤ (j : ℝ) + 4*n := by exact_mod_cast h1
    have h2' : (j : ℝ) + 4*n + 2 ≤ (k (R j) : ℝ) + n := by exact_mod_cast h2
    exact ⟨Or.inr he, by linarith only [h1', he], by linarith only [h2', he]⟩

theorem OuterObstruction : BandStatement.OuterObstruction := by
  intro M n L hn mesh hi hR
  obtain ⟨inner, hinner⟩ := hi
  obtain ⟨k, y, hk, hy⟩ := lifted_columns (L M) hR
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let θ := fun a => if k a = 4*n then (0 : ℝ) else (k a : ℝ) / n
  have hθ : ∀ a, 0 ≤ θ a ∧ θ a < 4 := by
    intro a
    by_cases ha : k a = 4*n
    · simp only [θ, if_pos ha]
      exact ⟨le_rfl, by norm_num⟩
    · simp only [θ, if_neg ha]
      refine ⟨div_nonneg (Nat.cast_nonneg _) hn'.le, (div_lt_iff₀ hn').mpr ?_⟩
      exact_mod_cast lt_of_le_of_ne (hk a) ha
  let x := fun j => y j / n
  have hx : ∀ j, j ≤ 4*n → ∃ z : ℤ, x j = θ (L M j) + 4 * (z : ℝ) := by
    intro j hj
    have h4 : (4 : ℝ) * n / n = 4 := mul_div_cancel_right₀ _ hn'.ne'
    by_cases ha : k (L M j) = 4*n
    · have ha' : (k (L M j) : ℝ) = 4*n := by exact_mod_cast ha
      rcases (hy j hj).1 with he | he
      · refine ⟨1, ?_⟩
        simp only [x, he, ha', h4, θ, if_pos ha, Int.cast_one, mul_one, zero_add]
      · refine ⟨0, ?_⟩
        simp only [x, he, ha', sub_self, zero_div, θ, if_pos ha, Int.cast_zero,
          mul_zero, zero_add]
    · rcases (hy j hj).1 with he | he
      · exact ⟨0, by simp [x, he, θ, ha]⟩
      · refine ⟨-1, ?_⟩
        simp only [x, he, sub_div, h4, θ, if_neg ha, Int.cast_neg, Int.cast_one]
        ring
  have hshort : ∀ j, j < 4*n → -1 < x (j+1) - x j ∧ x (j+1) - x j < 1 := by
    intro j hj
    obtain ⟨ha, hb⟩ := (hy j hj.le).2
    obtain ⟨hc, hd⟩ := (hy (j+1) hj).2
    rw [Nat.cast_add, Nat.cast_one] at hc hd
    simp only [x, ← sub_div]
    constructor
    · apply (lt_div_iff₀ hn').mpr
      linarith only [ha, hd]
    · apply (div_lt_iff₀ hn').mpr
      linarith only [hb, hc]
  have hz := Annulus.ZeroWinding M (4*n) L mesh inner hinner θ hθ x hx hshort
  have ha := (hy 0 (Nat.zero_le _)).2.1
  have hb := (hy (4*n) le_rfl).2.2
  rw [Nat.cast_zero] at ha
  rw [Nat.cast_mul, Nat.cast_ofNat] at hb
  have hne : x 0 < x (4*n) := by
    apply (div_lt_div_iff_of_pos_right hn').mpr
    linarith only [ha, hb, hn']
  exact hne.ne hz.symm

end Problems.DiskFive.Outer
