import Problems.DiskFive.Lower.Base

/-! The open intersection of the three unit disks has diameter at most one,
and the distance one itself is excluded. -/

namespace Problems.DiskFive.Lower

open Problems.DiskFive.Statement

/-- If q − p is a nonnegative linear combination of Q − P and R − P,
then |q − p|² ≤ |q − P|². Only the disk inequalities actually used appear. -/
private theorem cone {P Q R p q : Point} {a b : ℝ}
    (hPQ : sqDist P Q = 1) (hPR : sqDist P R = 1)
    (hpQ : sqDist p Q < 1) (hpR : sqDist p R < 1)
    (hqP : sqDist q P < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : q.1 - p.1 = a*(Q.1-P.1) + b*(R.1-P.1))
    (hy : q.2 - p.2 = a*(Q.2-P.2) + b*(R.2-P.2)) :
    sqDist p q < 1 := by
  unfold sqDist at *
  have hQ : 0 ≤ (p.1-P.1)*(Q.1-P.1) + (p.2-P.2)*(Q.2-P.2) := by
    linarith only [hPQ, hpQ, sq_nonneg (p.1-P.1), sq_nonneg (p.2-P.2)]
  have hR : 0 ≤ (p.1-P.1)*(R.1-P.1) + (p.2-P.2)*(R.2-P.2) := by
    linarith only [hPR, hpR, sq_nonneg (p.1-P.1), sq_nonneg (p.2-P.2)]
  have hu : 0 ≤ (p.1-P.1)*(q.1-p.1) + (p.2-P.2)*(q.2-p.2) := by
    rw [hx, hy]
    linarith only [mul_nonneg ha hQ, mul_nonneg hb hR]
  linarith only [hu, hqP, sq_nonneg (p.1-P.1), sq_nonneg (p.2-P.2)]

private def pairPos (a b c : ℝ) : Prop :=
  (0 ≤ b ∧ 0 ≤ c) ∨ (0 ≤ c ∧ 0 ≤ a) ∨ (0 ≤ a ∧ 0 ≤ b)

private theorem pairPos_or (a b c : ℝ) :
    pairPos a b c ∨ pairPos (-a) (-b) (-c) := by
  rcases le_total 0 a with ha | ha
  · rcases le_total 0 b with hb | hb
    · exact .inl (.inr (.inr ⟨ha, hb⟩))
    · rcases le_total 0 c with hc | hc
      · exact .inl (.inr (.inl ⟨hc, ha⟩))
      · exact .inr (.inl ⟨neg_nonneg.mpr hb, neg_nonneg.mpr hc⟩)
  · rcases le_total 0 b with hb | hb
    · rcases le_total 0 c with hc | hc
      · exact .inl (.inl ⟨hb, hc⟩)
      · exact .inr (.inr (.inl ⟨neg_nonneg.mpr hc, neg_nonneg.mpr ha⟩))
    · exact .inr (.inr (.inr ⟨neg_nonneg.mpr ha, neg_nonneg.mpr hb⟩))

/-- Any difference of coordinates decomposes into the three edge cones or
their negatives. For a direction (u,v), the coefficients of the vertices are
4hu, -2hu+v, -2hu-v. -/
private theorem central_forward {h : ℝ} (H : Param h) {p q : Point}
    (hp : central h p) (hq : central h q)
    (hpair : pairPos (4*h*(q.1-p.1))
        (-2*h*(q.1-p.1) + (q.2-p.2)) (-2*h*(q.1-p.1) - (q.2-p.2))) :
    sqDist p q < 1 := by
  have hab : sqDist (A h) (B h) = 1 := by
    simp only [sqDist, A, B]
    linarith only [H.2]
  have hbc : sqDist (B h) (C h) = 1 := by
    simp only [sqDist, B, C]
    ring
  have hca : sqDist (C h) (A h) = 1 := by
    simp only [sqDist, C, A]
    linarith only [H.2]
  have hs := congrArg (fun t => t*(q.1-p.1)) H.2
  obtain ⟨hpa, hpb, hpc⟩ := hp
  obtain ⟨hqa, hqb, hqc⟩ := hq
  rcases hpair with ⟨b, c⟩ | ⟨c, a⟩ | ⟨a, b⟩
  · refine cone hab ((dist_symm _ _).trans hca) hpb hpc hqa b c ?_ ?_
    all_goals simp only [A, B, C]; linarith only [hs]
  · refine cone hbc ((dist_symm _ _).trans hab) hpc hpa hqb c a ?_ ?_
    all_goals simp only [A, B, C]; linarith only [hs]
  · refine cone hca ((dist_symm _ _).trans hbc) hpa hpb hqc a b ?_ ?_
    all_goals simp only [A, B, C]; linarith only [hs]

theorem central_dist {h : ℝ} (H : Param h) {p q : Point}
    (hp : central h p) (hq : central h q) :
    sqDist p q < 1 := by
  rcases pairPos_or (4*h*(q.1-p.1)) (-2*h*(q.1-p.1) + (q.2-p.2))
      (-2*h*(q.1-p.1) - (q.2-p.2)) with hpq | hqp
  · exact central_forward H hp hq hpq
  · rw [dist_symm]
    apply central_forward H hq hp
    convert hqp using 1 <;> ring

end Problems.DiskFive.Lower
