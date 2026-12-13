import Problems.DiskFive.BridgeStatement
import Problems.DiskFive.Critical

/-!
The upper-bound proof with six explicit inputs. All conclusions here are
conditional. The main output uses the closed-radius four-color construction
only for the threshold and infimum, not for the strict inequality.
-/
namespace Problems.DiskFive.Bridge

open Problems.DiskFive.Statement Problems.DiskFive.CriticalStatement

private noncomputable def xy (z : ℂ) : Point := (z.re,z.im)

private theorem sq_distance (x y : ℂ) :
    sqDist (xy x) (xy y) = ‖x-y‖^2 := by
  simp only [sqDist,xy,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

private theorem inside {R : ℝ} {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) R) :
    sqDist (xy z) (0,0) < R^2 := by
  rw [Metric.mem_ball,dist_zero_right] at hz
  change sqDist (xy z) (xy 0) < R^2
  rw [sq_distance,sub_zero]
  nlinarith only [hz,norm_nonneg z]

theorem OpenBridge : BridgeStatement.OpenBridge := by
  intro ht he hs hf ha hc R hlo hhi
  have hr : 3/4 < R := Critical.critical_data.1.trans hlo
  have hr0 : 0 < R := by linarith only [hr]
  have hr1 : R < 1 := by linarith only [hhi]
  obtain ⟨H,s,hparam⟩ := Critical.parameters hlo hhi
  intro color
  by_contra h
  have hproper : Transfer.Statement.ProperOnDisk R (fun z => color (xy z)) := by
    intro x y hx hy hxy heq
    apply h
    exact ⟨xy x,xy y,inside hx,inside hy,by rw [sq_distance,hxy,one_pow],heq⟩
  obtain ⟨d,hd⟩ := ht R hr0 hr1 _ hproper
  obtain ⟨hu,P,hP⟩ := hs R d hd (he R d hd)
  apply hc
  apply ha d hd.1 R hr hu
  intro x hx
  have hxr : ‖x‖ < R := lt_of_le_of_lt hx.2 hr
  have hg := hf H s R hparam P _ hP x hx
  simpa only [Forest.diskGraph,if_pos hxr] using hg

theorem FiniteBridge : BridgeStatement.FiniteBridge :=
  fun ht he hs hf ha hc => Critical.SharpFinite (OpenBridge ht he hs hf ha hc)

theorem ThresholdBridge : BridgeStatement.ThresholdBridge :=
  fun ht he hs hf ha hc => Critical.SharpThreshold (FiniteBridge ht he hs hf ha hc)

theorem InfimumBridge : BridgeStatement.InfimumBridge :=
  fun ht he hs hf ha hc => Critical.SharpInf (ThresholdBridge ht he hs hf ha hc)

theorem MainBridge : BridgeStatement.MainBridge :=
  fun ht he hs hf ha hc => Critical.Main (FiniteBridge ht he hs hf ha hc)

end Problems.DiskFive.Bridge
