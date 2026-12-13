import Problems.DiskFive.GeometryStatement

/-!
Sharp geometric threshold for the annular argument.
H = √3/2 and s = 1/√3 are specified by positive-root identities.
No point-set coloring theorem is assumed or asserted by these inequalities.
-/
namespace Problems.DiskFive.SharpGeometryStatement

open Problems.DiskFive.Statement
open Problems.DiskFive.GeometryStatement (norm2 x fp fm plus)

def Parameters (H s R : ℝ) : Prop :=
  0 < H ∧ H^2 = 3/4 ∧ s = 2*H/3 ∧ 0 < R ∧
  4/3 - s < R^2 ∧ R^2 < (87/100)^2

noncomputable def cosine (t R : ℝ) : ℝ := (1 + t^2 - R^2) / (2*t)
noncomputable def upper (t R S : ℝ) : Point := (-cosine t R, S)
noncomputable def lower (t R S : ℝ) : Point := (-cosine t R, -S)

def Interior (R : ℝ) (p : Point) : Prop := norm2 p < R^2

/-- The split at s is needed only to choose the two mixed pairs. -/
def SharpCosine : Prop :=
  ∀ H s R t : ℝ, Parameters H s R → 49/100 ≤ t → t < R →
    0 < cosine t R ∧ cosine t R < 3/5 ∧ 3/5 < H ∧
    (t < s → cosine t R < 1/2) ∧
    (s ≤ t → cosine t R - 1/2 < (t - s)/2)

def SharpEndpoints : Prop :=
  ∀ H s R t S : ℝ, Parameters H s R → s ≤ t → t < R →
  0 < S → S^2 = 1 - (cosine t R)^2 →
    norm2 (upper t R S) = 1 ∧ norm2 (lower t R S) = 1 ∧
    norm2 (fp H) = 1 ∧ norm2 (fm H) = 1 ∧ sqDist (fp H) (fm H) = 1 ∧
    norm2 (plus (x t) (upper t R S)) = R^2 ∧
    norm2 (plus (x t) (lower t R S)) = R^2 ∧
    Interior R (plus (x t) (fp H)) ∧ Interior R (plus (x t) (fm H)) ∧
    Interior R (plus (plus (x t) (upper t R S)) (lower t R S)) ∧
    Interior R (plus (plus (x t) (upper t R S)) (fm H)) ∧
    Interior R (plus (plus (x t) (lower t R S)) (fp H)) ∧
    1 < 2*H*(t - cosine t R) + S

def SharpVisibility : Prop :=
  ∀ (H s R t ρ : ℝ) (e : Point), Parameters H s R → 49/100 ≤ t → t ≤ 3/4 →
    norm2 e = 1 → Interior R (plus (x t) e) →
    0 ≤ ρ → ρ^2 = norm2 (plus (x t) e) →
    1/4 ≤ ρ ∧ (ρ - H)^2 + 1/4 < R^2

/-- At least one vertex of any unit equilateral triangle has distance ≥ s
from the origin, expressed by its squared distance. -/
def TriangleRadius : Prop :=
  ∀ a b c : Point, sqDist a b = 1 → sqDist b c = 1 → sqDist c a = 1 →
    1/3 ≤ norm2 a ∨ 1/3 ≤ norm2 b ∨ 1/3 ≤ norm2 c

end Problems.DiskFive.SharpGeometryStatement
