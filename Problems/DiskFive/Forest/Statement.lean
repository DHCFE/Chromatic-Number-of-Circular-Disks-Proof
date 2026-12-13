import Problems.DiskFive.OAI.Geometry.PlaneColoring.Coloring
import Problems.DiskFive.PaletteStatement
import Problems.DiskFive.SharpGeometryStatement
import Problems.DiskFive.CoverStatement

/-!
Interface between circle sampling and the geometry of an annulus.
All assertions involving angles refer to Lebesgue measure on ℝ.
No dependence on the center is assumed measurable.
-/
noncomputable section
namespace Problems.DiskFive.Forest

open Set MeasureTheory
open Problems.DiskFive.PaletteStatement
open Problems.DiskFive.SharpGeometryStatement (Parameters)

abbrev Pal := ℂ → ℝ → Palette
abbrev Graph := ℂ → SimpleGraph Color
def dir (t : ℝ) : ℂ := Circle.exp t
def κ : ℝ := Real.pi / 3
def Visible (R : ℝ) (x : ℂ) (t : ℝ) : Prop := ‖x + dir t‖ < R
def Neighbor (R : ℝ) (x : ℂ) (t : ℝ) : Prop :=
  Visible R x t ∧ (Visible R x (t + κ) ∨ Visible R x (t - κ))
def Occurs (P : Pal) (x : ℂ) (t : ℝ) (X : Palette) : Prop :=
  ∀ U : Set ℝ, IsOpen U → t ∈ U → 0 < volume {u | u ∈ U ∧ P x u = X}

/-- An ordered pair of nonempty disjoint palettes exhausting the four colors. -/
def Split (X Y : Palette) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ ∀ i : Color, i ∈ X ∨ i ∈ Y

structure Laws (R : ℝ) (P : Pal) (G : Graph) : Prop where
  rotate (x : ℂ) : ∀ᵐ t : ℝ, Disjoint (P x t) (P x (t + κ))
  spare (x : ℂ) : ∀ᵐ t : ℝ, ∀ᵐ u : ℝ,
    Visible R (x + dir t) u → Spare (P x t) (P x u)
  room (x : ℂ) : ∀ᵐ t : ℝ,
    (∃ u : ℝ, Visible R (x + dir t) u ∧ Visible R (x + dir t) (u + κ)) →
      (P x t).card ≤ 2
  avoid (x : ℂ) (i j : Color) : (G x).Adj i j → ∀ᵐ t : ℝ,
    Visible R x t → ¬ P x t ⊆ {i, j}
  follower (x : ℂ) (t : ℝ) (X : Palette) : Occurs P x t X →
    ∀ᵐ u : ℝ, Visible R (x + dir t) u →
      ∃ i ∈ P (x + dir t) u, i ∉ X
  cross (x : ℂ) (t : ℝ) (X Y : Palette) : Split X Y → Visible R x t →
    Occurs P x t X → Occurs P x t Y →
    ∃ i ∈ X, ∃ j ∈ Y, (G (x + dir t)).Adj i j

/-- The high-radius endpoint obstruction, used twice. -/
def Endpoint : Prop :=
  ∀ (H s R : ℝ), Parameters H s R → ∀ (P : Pal) (G : Graph), Laws R P G →
  ∀ x : ℂ, s ≤ ‖x‖ → ‖x‖ < R → ∀ X Y : Palette, Split X Y →
    (∀ᵐ t : ℝ, Neighbor R x t → P x t = X ∨ P x t = Y) → False

/-- The main conclusion needed at the topological step. -/
def ForestConclusion : Prop :=
  ∀ (H s R : ℝ), Parameters H s R → ∀ (P : Pal) (G : Graph), Laws R P G →
    ∀ x ∈ CoverStatement.annulus, (G x).IsAcyclic

end Problems.DiskFive.Forest
