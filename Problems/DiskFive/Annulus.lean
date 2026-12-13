import Problems.DiskFive.AnnulusStatement
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
The combinatorial part of the interval-distance obstruction.
The finite cut argument avoids decomposing a balanced directed multigraph.
-/
namespace Problems.DiskFive.Annulus

open Problems.DiskFive.AnnulusStatement

private theorem triangle (w : ℕ → ℕ → ℝ) (hw : ∀ a b, w a b = -w b a)
    (a b c : ℕ) (h : Few a b c) : w a b + w b c = w a c := by
  have hz : ∀ i, w i i = 0 := by
    intro i
    linarith only [hw i i]
  rcases h with he | he | he
  · subst b
    rw [hz, zero_add]
  · subst c
    rw [hz, add_zero]
  · subst c
    linarith only [hw a b, hz a]

/-- Induction over the columns. The vertical edges at the ends are retained. -/
private theorem strip (w : ℕ → ℕ → ℝ) (hw : ∀ a b, w a b = -w b a)
    (A B : ℕ → ℕ) (N : ℕ)
    (h : ∀ j, j < N → Few (A j) (A (j+1)) (B (j+1)) ∧ Few (A j) (B (j+1)) (B j)) :
    flux w A N + w (A N) (B N) = flux w B N + w (A 0) (B 0) := by
  induction N with
  | zero => simp only [flux]
  | succ n ih =>
    have hold := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    obtain ⟨h1, h2⟩ := h n (Nat.lt_succ_self n)
    simp only [flux]
    linarith only [hold, triangle w hw _ _ _ h1, triangle w hw _ _ _ h2,
      hw (B (n+1)) (B n)]

/-- Periodicity cancels the remaining vertical edges. -/
theorem Conservation : AnnulusStatement.Conservation := by
  intro M N L mesh w hw
  have h : ∀ r, r ≤ M → flux w (L r) N = flux w (L 0) N := by
    intro r
    induction r with
    | zero => exact fun _ => rfl
    | succ r ih =>
      intro hr
      have he := strip w hw (L r) (L (r+1)) N (mesh.2 r hr)
      rw [mesh.1 r (Nat.le_of_succ_le hr), mesh.1 (r+1) hr] at he
      exact (add_right_cancel he).symm.trans (ih (Nat.le_of_succ_le hr))
  exact h M le_rfl

/-- Four numbers cannot supply five strictly increasing values. -/
private theorem no_five (u : Fin 4 → ℝ) (a b c d e : Fin 4)
    (hab : u a < u b) (hbc : u b < u c) (hcd : u c < u d) (hde : u d < u e) :
    False := by
  have h₁ := ne_of_apply_ne u hab.ne
  have h₂ := ne_of_apply_ne u (hab.trans hbc).ne
  have h₃ := ne_of_apply_ne u ((hab.trans hbc).trans hcd).ne
  have h₄ := ne_of_apply_ne u (((hab.trans hbc).trans hcd).trans hde).ne
  have h₅ := ne_of_apply_ne u hbc.ne
  have h₆ := ne_of_apply_ne u (hbc.trans hcd).ne
  have h₇ := ne_of_apply_ne u ((hbc.trans hcd).trans hde).ne
  have h₈ := ne_of_apply_ne u hcd.ne
  have h₉ := ne_of_apply_ne u (hcd.trans hde).ne
  have h₁₀ := ne_of_apply_ne u hde.ne
  have h := Finset.card_le_univ ({a,b,c,d,e} : Finset (Fin 4))
  simp [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀] at h

/-- Starting at the minimum, successive failures of an open gap of length one
would force five distinct representatives. Equalities at the ends are allowed. -/
private theorem find_gap (u : Fin 4 → ℝ) (a : Fin 4) (ha : ∀ i, u a ≤ u i) :
    ∃ b : Fin 4, u a ≤ u b ∧ u b ≤ u a + 3 ∧ ∀ i, u i ≤ u b ∨ u b + 1 ≤ u i := by
  by_contra h
  have step : ∀ i, u i ≤ u a + 3 → ∃ j, u i < u j ∧ u j < u i + 1 := by
    intro i hi
    by_contra hn
    apply h
    refine ⟨i, ha i, hi, ?_⟩
    intro j
    rcases le_or_gt (u j) (u i) with hle | hlt
    · exact Or.inl hle
    · exact Or.inr (le_of_not_gt (fun hlt' => hn ⟨j, hlt, hlt'⟩))
  obtain ⟨b, hab, hb⟩ := step a (by linarith)
  obtain ⟨c, hbc, hc⟩ := step b (by linarith only [hb])
  obtain ⟨d, hcd, hd⟩ := step c (by linarith only [hb, hc])
  obtain ⟨e, hde, _⟩ := step d (by linarith only [hb, hc, hd])
  exact no_five u a b c d e hab hbc hcd hde

/-- Put all representatives in a common interval of length four and the inner
ones in a subinterval of length three by cutting immediately after a gap endpoint. -/
private theorem representatives (θ : ℕ → ℝ) (hθ : ∀ a, 0 ≤ θ a ∧ θ a < 4)
    (inner : Fin 4 → ℕ) :
    ∃ φ : ℕ → ℝ,
      (∀ a, ∃ k : ℤ, θ a = φ a + 4 * (k : ℝ)) ∧
      (∀ a b, -4 ≤ φ b - φ a ∧ φ b - φ a ≤ 4) ∧
      (∀ i j, -3 ≤ φ (inner j) - φ (inner i) ∧ φ (inner j) - φ (inner i) ≤ 3) := by
  let u := fun i => θ (inner i)
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ u Finset.univ_nonempty
  have hmin : ∀ i, u a ≤ u i := fun i => ha i (Finset.mem_univ _)
  obtain ⟨b, _, ht', hgap⟩ := find_gap u a hmin
  let t := u b
  have ht0 : 0 ≤ t := (hθ (inner b)).1
  have ht4 : t < 4 := (hθ (inner b)).2
  change t ≤ u a + 3 at ht'
  let φ := fun i => if θ i ≤ t then θ i + 4 else θ i
  have hb : ∀ i, t ≤ φ i ∧ φ i ≤ t + 4 := by
    intro i
    by_cases hi : θ i ≤ t
    · simp only [φ, if_pos hi]
      constructor
      · linarith only [ht4, (hθ i).1]
      · linarith only [hi]
    · simp only [φ, if_neg hi]
      constructor <;> linarith only [hi, ht0, (hθ i).2]
  have hb' : ∀ i, t + 1 ≤ φ (inner i) := by
    intro i
    by_cases hi : θ (inner i) ≤ t
    · simp only [φ, if_pos hi]
      have h : u a ≤ θ (inner i) := hmin i
      linarith only [h, ht']
    · simp only [φ, if_neg hi]
      exact (hgap i).resolve_left hi
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : θ i ≤ t
    · refine ⟨-1, ?_⟩
      simp only [φ, if_pos hi, Int.cast_neg, Int.cast_one]
      ring
    · exact ⟨0, by simp [φ, hi]⟩
  · intro i j
    constructor <;> linarith only [(hb i).1, (hb i).2, (hb j).1, (hb j).2]
  · intro i j
    constructor <;> linarith only [hb' i, hb' j, (hb (inner i)).2, (hb (inner j)).2]


/-- Preserve differences in [-3,3], moving only larger ones by a full turn. -/
private noncomputable def wrap (d : ℝ) : ℝ :=
  if d < -3 then d + 4 else if 3 < d then d - 4 else d

private theorem wrap_neg (d : ℝ) : wrap (-d) = -wrap d := by
  unfold wrap
  split_ifs <;> linarith

private theorem wrap_same (d : ℝ) (hd : -3 ≤ d ∧ d ≤ 3) : wrap d = d := by
  simp only [wrap, if_neg (not_lt.mpr hd.1), if_neg (not_lt.mpr hd.2)]

/-- The real lift of a short step is forced: no distinct numbers in (-1,1)
and [-3,3] can differ by an integer multiple of four. -/
private theorem wrap_short (d x : ℝ) (hd : -4 ≤ d ∧ d ≤ 4) (hx : -1 < x ∧ x < 1)
    (k : ℤ) (hk : x = d + 4 * (k : ℝ)) : wrap d = x := by
  have unique : ∀ e : ℝ, -3 ≤ e ∧ e ≤ 3 →
      ∀ l : ℤ, x = e + 4 * (l : ℝ) → e = x := by
    intro e he l hl
    have hlo : (-1 : ℝ) < (l : ℝ) := by linarith only [hl, he.2, hx.1]
    have hhi : (l : ℝ) < 1 := by linarith only [hl, he.1, hx.2]
    have hlo' : (-1 : ℤ) < l := by exact_mod_cast hlo
    have hhi' : l < (1 : ℤ) := by exact_mod_cast hhi
    have hz : l = 0 := by omega
    simpa [hz] using hl.symm
  unfold wrap
  split_ifs with h₁ h₂
  · refine unique _ ⟨by linarith only [hd.1], by linarith only [h₁]⟩ (k-1) ?_
    rw [Int.cast_sub, Int.cast_one]
    linarith only [hk]
  · refine unique _ ⟨by linarith only [h₂], by linarith only [hd.2]⟩ (k+1) ?_
    rw [Int.cast_add, Int.cast_one]
    linarith only [hk]
  · exact unique d ⟨le_of_not_gt h₁, le_of_not_gt h₂⟩ k hk

private theorem telescope (w : ℕ → ℕ → ℝ) (row : ℕ → ℕ) (x : ℕ → ℝ) (N : ℕ)
    (h : ∀ j, j < N → w (row j) (row (j+1)) = x (j+1) - x j) :
    flux w row N = x N - x 0 := by
  induction N with
  | zero => simp [flux]
  | succ n ih =>
    rw [flux, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]
    ring

theorem ZeroWinding : AnnulusStatement.ZeroWinding := by
  intro M N L mesh inner hi θ hθ x hx hshort
  obtain ⟨φ, hφ, hall, hinner⟩ := representatives θ hθ inner
  let w := fun a b => wrap (φ b - φ a)
  have hw : ∀ a b, w a b = -w b a := by
    intro a b
    exact (by simpa only [neg_sub] using wrap_neg (φ a - φ b))
  have h0 : flux w (L 0) N = 0 := by
    have h := telescope w (L 0) (fun j => φ (L 0 j)) N (by
      intro j hj
      obtain ⟨a, ha⟩ := hi j hj.le
      obtain ⟨b, hb⟩ := hi (j+1) hj
      rw [ha, hb]
      exact wrap_same _ (hinner a b))
    simpa only [mesh.1 0 (Nat.zero_le _), sub_self] using h
  have hM : flux w (L M) N = x N - x 0 := by
    apply telescope
    intro j hj
    obtain ⟨k, hk⟩ := hx j hj.le
    obtain ⟨l, hl⟩ := hx (j+1) hj
    obtain ⟨u, hu⟩ := hφ (L M j)
    obtain ⟨v, hv⟩ := hφ (L M (j+1))
    refine wrap_short _ _ (hall _ _) (hshort j hj) (v + l - (u + k)) ?_
    rw [Int.cast_sub, Int.cast_add, Int.cast_add]
    linarith only [hk, hl, hu, hv]
  have he := Conservation M N L mesh w hw
  rw [h0, hM] at he
  exact sub_eq_zero.mp he

end Problems.DiskFive.Annulus
