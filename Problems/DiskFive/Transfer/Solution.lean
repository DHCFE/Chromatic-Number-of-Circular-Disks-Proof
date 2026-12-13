/- The use of measurable versions and positive orthogonal fields adapts
   openai/math, lean/OAI/Geometry/PlaneColoring/BorelTransfer.lean at
   0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0, ../OAI/LICENSE).
   The sum here is positive on an entire disk in each sample. -/
import Problems.DiskFive.Transfer.Sample
import Problems.DiskFive.Transfer.Total

namespace Problems.DiskFive.Transfer
noncomputable section
open MeasureTheory OAI.PlaneFiveColor.Spectral OAI.EuclideanFiveColor

lemma weak_of_model (R : ℝ) (k : ℕ) [NeZero k] (ω : Space R k)
    (hr : ResidualVanishing R k ω) : ∃ d : ℂ → Fin k, Statement.WeakOnDisk R d := by
  have hex (i : Fin k) := exists_measurable_field (measure R k ω)
    (fieldVector R k ω i) (fieldVector_continuous R k ω i)
  choose F hm hae using hex
  refine sample_disk (measure R k ω) (region R k) (region_measurable R k)
    (region_covers dense_E) (fun i p => (F i p).re)
    (fun i => Complex.continuous_re.measurable.comp (hm i)) ?_ ?_
  · intro x
    have hs := Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin k => fieldVector R k ω i x)
    filter_upwards [fieldSum_positive R k ω x, ae_all_iff.mpr (fun i => hae i x), hs]
      with η hpos he hsum
    intro hmemb
    have h := hpos hmemb
    unfold fieldSum at h
    rw [hsum, Complex.re_sum] at h
    simpa only [he] using h
  · intro x u
    apply ae_all_iff.mpr
    intro i
    have hz := positive_orthogonal (measure R k ω)
      (fieldVector R k ω i x) (fieldVector R k ω i (x+u))
      ((fieldVector_range R k ω i x).mono fun _ h => ⟨h.1, h.2.1⟩)
      ((fieldVector_range R k ω i (x+u)).mono fun _ h => ⟨h.1, h.2.1⟩)
      (fieldVector_unit_correlation R k ω hr i x u)
    filter_upwards [hae i x, hae i (x+u), hz] with η h1 h2 h3
    simpa only [h1, h2] using h3

/-- A proper colouring of the algebraic points in an open disk of radius in (0,1) yields a
Borel weak colouring of the same disk, with the same finite palette. -/
theorem algebraic_to_weak {R : ℝ} (hR : 0 < R) (hR' : R < 1)
    {k : ℕ} [NeZero k] (c : E → Fin k) (hc : Statement.ProperOnAlgebraicDisk R c) :
    ∃ d : ℂ → Fin k, Statement.WeakOnDisk R d := by
  obtain ⟨ω⟩ := exists_space hR hR' c hc
  exact weak_of_model R k ω (residual_fourier (representation R k ω) (rotation R k ω)
    (rotation_covariance R k ω))

theorem AlgebraicDiskTransfer : Statement.AlgebraicDiskTransfer := by
  intro R hR hR' c hc
  exact algebraic_to_weak hR hR' c hc

theorem proper_to_weak {R : ℝ} (hR : 0 < R) (hR' : R < 1)
    {k : ℕ} [NeZero k] (c : ℂ → Fin k) (hc : Statement.ProperOnDisk R c) :
    ∃ d : ℂ → Fin k, Statement.WeakOnDisk R d := by
  apply algebraic_to_weak hR hR' (fun x : E => c (x : ℂ))
  intro x y hx hy hxy
  exact hc (x : ℂ) (y : ℂ) hx hy hxy

theorem DiskTransfer : Statement.DiskTransfer := by
  intro R hR hR' c hc
  exact Problems.DiskFive.Transfer.proper_to_weak hR hR' c hc

/-- A single replay checks both theorems and their shared spectral argument. -/
theorem Both : Statement.AlgebraicDiskTransfer ∧ Statement.DiskTransfer :=
  ⟨AlgebraicDiskTransfer, DiskTransfer⟩

end
end Problems.DiskFive.Transfer
