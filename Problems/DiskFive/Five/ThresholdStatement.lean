import Problems.DiskFive.CriticalStatement

/-!
Uniform formulation for every center and either boundary convention.
For a finite palette, "exactly five" means admitting a five-coloring
and admitting no four-coloring. The radius is restricted to [0,1].
-/
namespace Problems.DiskFive.Five.ThresholdStatement

open Problems.DiskFive.Statement Problems.DiskFive.CriticalStatement

def Colorable (k : ℕ) (D : Point → Prop) : Prop :=
  ∃ c : Point → Fin k, ∀ p q : Point, D p → D q → sqDist p q = 1 → c p ≠ c q

def ExactlyFive (D : Point → Prop) : Prop := Colorable 5 D ∧ ¬ Colorable 4 D

def Closed (o : Point) (R : ℝ) (p : Point) : Prop := sqDist p o ≤ R^2

def Open (o : Point) (R : ℝ) (p : Point) : Prop := sqDist p o < R^2

/-- The exact chromatic number throughout the supercritical interval,
uniformly for open and closed disks. The upper direction on existence
of five-chromatic finite graphs remains an explicit input. -/
def DiskSpectrum : Prop :=
  ∀ R : ℝ, 0 ≤ R → R ≤ 1 → ∀ o : Point,
    (ExactlyFive (Closed o R) ↔ critical < R) ∧
    (ExactlyFive (Open o R) ↔ critical < R)

/-- Conditional version until the upper bound is assembled. -/
def FromSharpFinite : Prop := SharpFinite → DiskSpectrum

end Problems.DiskFive.Five.ThresholdStatement
