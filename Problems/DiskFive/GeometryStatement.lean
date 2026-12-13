import Problems.DiskFive.Statement

/-!
Elementary two-dimensional estimates at radius 9/10.
The positive root H of H² = 3/4 is √3/2, used as the height of a unit
equilateral triangle. All distances are squared in the actual predicates.
-/
namespace Problems.DiskFive.GeometryStatement

open Problems.DiskFive.Statement

def RangeT (t : ℝ) : Prop := 4999/10000 ≤ t ∧ t ≤ 3/4

noncomputable def C (t : ℝ) : ℝ := (1 + t^2 - (9/10)^2) / (2*t)

noncomputable def x (t : ℝ) : Point := (t, 0)
noncomputable def ep (t S : ℝ) : Point := (-C t, S)
noncomputable def em (t S : ℝ) : Point := (-C t, -S)
noncomputable def fp (H : ℝ) : Point := (-H, 1/2)
noncomputable def fm (H : ℝ) : Point := (-H, -1/2)
noncomputable def plus (p q : Point) : Point := (p.1 + q.1, p.2 + q.2)
noncomputable def norm2 (p : Point) : ℝ := sqDist p (0, 0)

def Inside (p : Point) : Prop := norm2 p < (9/10)^2

def CosineBounds : Prop := ∀ t : ℝ, RangeT t → 0 < C t ∧ C t < 1

def EndpointGeometry : Prop :=
  ∀ t S H : ℝ, RangeT t → 0 < S → S^2 = 1 - (C t)^2 → 0 < H → H^2 = 3/4 →
    norm2 (ep t S) = 1 ∧ norm2 (em t S) = 1 ∧
    norm2 (fp H) = 1 ∧ norm2 (fm H) = 1 ∧ sqDist (fp H) (fm H) = 1 ∧
    norm2 (plus (x t) (ep t S)) = (9/10)^2 ∧
    norm2 (plus (x t) (em t S)) = (9/10)^2 ∧
    Inside (plus (x t) (fp H)) ∧ Inside (plus (x t) (fm H)) ∧
    Inside (plus (plus (x t) (ep t S)) (em t S)) ∧
    Inside (plus (plus (x t) (ep t S)) (fm H)) ∧
    Inside (plus (plus (x t) (em t S)) (fp H)) ∧
    10001/10000 < 2*H*(t - C t) + S

def Visibility : Prop :=
  ∀ (t H ρ : ℝ) (e : Point), RangeT t → 0 < H → H^2 = 3/4 →
    norm2 e = 1 → Inside (plus (x t) e) →
    0 ≤ ρ → ρ^2 = norm2 (plus (x t) e) →
    1/4 ≤ ρ ∧ (ρ - H)^2 + 1/4 < (9/10)^2

end Problems.DiskFive.GeometryStatement
