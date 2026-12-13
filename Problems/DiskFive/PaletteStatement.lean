import Mathlib.Data.Fintype.Powerset

/-!
Finite implications for the four-color palette argument. Colors are renamed
so the possible cycle is 0–1–2 or 0–1–2–3, and the forbidden crossing edge
of the partition {0,1} | {2,3} is 0–2.
-/
namespace Problems.DiskFive.PaletteStatement

abbrev Color := Fin 4
abbrev Palette := Finset Color

def Room : Prop :=
  ∀ (p : Palette) (a b : Color), a ≠ b → a ∉ p → b ∉ p → p.card ≤ 2

def TriangleRule : Prop :=
  ∀ p : Palette, p.card ≤ 2 → ¬p ⊆ {0,1} → ¬p ⊆ {1,2} → ¬p ⊆ {2,0} → 3 ∈ p

def SquareRule : Prop :=
  ∀ p : Palette, p.card ≤ 2 → ¬p ⊆ {0,1} → ¬p ⊆ {1,2} → ¬p ⊆ {2,3} →
    ¬p ⊆ {3,0} → p = {0,2} ∨ p = {1,3}

abbrev MeetsBoth (p : Palette) : Prop :=
  (0 ∈ p ∨ 1 ∈ p) ∧ (2 ∈ p ∨ 3 ∈ p)

/-- Paired angles have disjoint palettes. Neither can use just the forbidden edge. -/
def CrossingRule : Prop :=
  ∀ p q : Palette, MeetsBoth p → MeetsBoth q → Disjoint p q →
  ¬p ⊆ {0,2} → ¬q ⊆ {0,2} →
    (p = {0,3} ∧ q = {1,2}) ∨ (p = {1,2} ∧ q = {0,3})

def Spare (p q : Palette) : Prop := ∃ i : Color, i ∉ p ∧ i ∉ q

/-- The pointwise contradiction after selecting four good angles.
A spare color exists at each of the three two-direction sums. -/
def EndpointRule : Prop :=
  ∀ X Y : Palette, X.Nonempty → Y.Nonempty → (∀ i : Color, i ∈ X ∨ i ∈ Y) →
  ∀ a b u v : Palette, (a = X ∨ a = Y) → (b = X ∨ b = Y) →
    (u = X ∨ u = Y) → (v = X ∨ v = Y) →
    Spare a b → Spare a v → Spare b u → Disjoint u v → False

end Problems.DiskFive.PaletteStatement
