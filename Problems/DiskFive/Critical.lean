import Problems.DiskFive.CriticalStatement
import Problems.DiskFive.Compact
import Problems.DiskFive.Lower.Solution
import Problems.DiskFive.SharpGeometryStatement

/-!
Reduce every stated radius conclusion to uncolorability of the open disk
in the narrow interval immediately above the critical value. The lower
bound is supplied by the independent closed-disk coloring.
-/
namespace Problems.DiskFive.Critical

open Problems.DiskFive.Statement Problems.DiskFive.CriticalStatement

private theorem offset : 0 < 1 / Real.sqrt 3 ∧ (1 / Real.sqrt 3)^2 = 1/3 := by
  constructor
  · exact one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  · rw [div_pow,one_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem critical_data : 3/4 < critical ∧ critical < 87/100 ∧
    critical^2 = 4/3 - 1 / Real.sqrt 3 := by
  obtain ⟨hs,he⟩ := offset
  have hl : (577:ℝ)/1000 < 1 / Real.sqrt 3 := by nlinarith only [hs,he]
  have hu : 1 / Real.sqrt 3 < 3/5 := by nlinarith only [he]
  have hg : 0 ≤ 4/3 - 1 / Real.sqrt 3 := by linarith only [hu]
  have hc : critical^2 = 4/3 - 1 / Real.sqrt 3 := Real.sq_sqrt hg
  have hp : 0 ≤ critical := Real.sqrt_nonneg _
  exact ⟨by nlinarith only [hp,hc,hu], by nlinarith only [hc,hl], hc⟩

theorem parameters {R : ℝ} (h1 : critical < R) (h2 : R < 87/100) :
    ∃ H s : ℝ, SharpGeometryStatement.Parameters H s R := by
  obtain ⟨hs,he⟩ := offset
  obtain ⟨hc,_,hc2⟩ := critical_data
  refine ⟨3 * (1 / Real.sqrt 3) / 2, 1 / Real.sqrt 3,
    by linarith only [hs], by linarith only [he], by ring, ?_, ?_, ?_⟩
  · linarith only [hc,h1]
  · nlinarith only [hc,hc2,h1]
  · nlinarith only [hc,h1,h2]

theorem SharpFinite (h : SharpOpen) : CriticalStatement.SharpFinite := by
  intro R hR
  obtain ⟨r,h1,h2⟩ := exists_between (lt_min hR critical_data.2.1)
  obtain ⟨h3,h4⟩ := lt_min_iff.mp h2
  have hr : 0 < r := by linarith only [critical_data.1,h1]
  obtain ⟨n,p,hp,hn,t,ht,ht',ht''⟩ :=
    (Compact.OpenCompactness r hr).mp (h r h1 h4)
  exact ⟨n,p,hp,hn,t,ht,ht'.trans h3,ht''⟩

theorem SharpThreshold (h : CriticalStatement.SharpFinite) : CriticalStatement.SharpThreshold := by
  intro R
  constructor
  · rintro ⟨hr,n,p,o,_,hn,hp⟩
    by_contra! hle
    have hsq : R^2 ≤ 4/3 - 1 / Real.sqrt 3 := by
      rw [← critical_data.2.2]
      exact pow_le_pow_left₀ hr hle 2
    exact Lower.FiniteLower _ offset.1 offset.2 n p o (fun i => (hp i).trans hsq) hn
  · intro hR
    obtain ⟨n,p,hp,hn,r,hr,hr',hc⟩ := h R hR
    exact ⟨hr.trans hr'.le,n,p,(0,0),hp,hn,fun i =>
      (hc i).trans (pow_le_pow_left₀ hr hr'.le 2)⟩

theorem SharpInf (h : CriticalStatement.SharpThreshold) : CriticalStatement.SharpInf := by
  have he : {R : ℝ | Achieved R} = Set.Ioi critical := Set.ext h
  unfold CriticalStatement.SharpInf
  rw [he,csInf_Ioi]

theorem Main (h : CriticalStatement.SharpFinite) : Statement.Main := by
  obtain ⟨n,p,hp,hn,r,hr,hr',hc⟩ := h 1 (by linarith only [critical_data.2.1])
  exact ⟨n,p,hp,⟨(0,0),r,hr,hr',hc⟩,hn⟩

end Problems.DiskFive.Critical
