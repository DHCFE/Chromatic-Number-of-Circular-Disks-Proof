import Problems.DiskFive.Algebraic.BridgeStatement
import Problems.DiskFive.Algebraic.Compact
import Problems.DiskFive.Critical

/-!
The same annulus obstruction as in DiskFive.Bridge, with an assignment on
the algebraic points as input. First shrink to a rational radius in the
range of the angular proof, then use compactness and minimality there.
-/
namespace Problems.DiskFive.Algebraic
open Problems.DiskFive.CriticalStatement

theorem SharpAlgebraicBridge : Statement.SharpAlgebraicBridge := by
  intro ht he hs hf ha hc R hlo
  obtain ⟨r, h₁, h₂⟩ := exists_rat_btwn (lt_min hlo Critical.critical_data.2.1)
  obtain ⟨hrR, hhi⟩ := lt_min_iff.mp h₂
  have hr : 3/4 < (r : ℝ) := Critical.critical_data.1.trans h₁
  have hr0 : 0 < (r : ℝ) := by linarith only [hr]
  have hr1 : (r : ℝ) < 1 := by linarith only [hhi]
  apply compact_exact (r := r) (by exact_mod_cast hr0) hrR (by exact_mod_cast hr1)
  intro c hp
  obtain ⟨H, s, hparam⟩ := Critical.parameters h₁ hhi
  obtain ⟨d, hd⟩ := ht r hr0 hr1 c hp
  obtain ⟨hu, P, hP⟩ := hs r d hd (he r d hd)
  apply hc
  apply ha d hd.1 r hr hu
  intro x hx
  have hxr : ‖x‖ < (r : ℝ) := lt_of_le_of_lt hx.2 hr
  have hg := hf H s r hparam P _ hP x hx
  simpa only [Forest.diskGraph, if_pos hxr] using hg

end Problems.DiskFive.Algebraic
