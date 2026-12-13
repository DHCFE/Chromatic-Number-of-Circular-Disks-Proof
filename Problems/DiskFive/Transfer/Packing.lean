import Problems.DiskFive.OAI.Analysis.PlaneSpectrum.Basic

/-!
Construct bounded nonnegative colour coordinates on separated copies of an open disk.
A maximal separated set avoids any choice of a periodic fundamental domain.
Only the sum of the coordinates needs to be continuous.
-/
namespace Problems.DiskFive.Transfer

noncomputable section

open Set OAI.PlaneFiveColor.Spectral

abbrev Weight := Set.Icc (0 : ℝ) 1

def total {k : ℕ} (w : Fin k → Weight) : ℝ := ∑ i, (w i : ℝ)

private theorem exists_packing :
    ∃ P : Set E, P.Pairwise (fun x y => 4 ≤ dist x y) ∧
      ∀ x : E, ∃ y ∈ P, dist x y ≤ 4 := by
  let A : Set (Set E) := {P | P.Pairwise (fun x y => 4 ≤ dist x y)}
  have h : ∀ c ⊆ A, IsChain (· ⊆ ·) c → ∃ U ∈ A, ∀ s ∈ c, s ⊆ U := by
    intro c hc hch
    refine ⟨⋃₀ c, ?_, fun _ => Set.subset_sUnion_of_mem⟩
    rintro x ⟨s, hs, hx⟩ y ⟨t, ht, hy⟩ hxy
    obtain rfl | hst := eq_or_ne s t
    · exact (hc hs : s.Pairwise _) hx hy hxy
    rcases hch hs ht hst with h' | h'
    · exact (hc ht : t.Pairwise _) (h' hx) hy hxy
    · exact (hc hs : s.Pairwise _) hx (h' hy) hxy
  obtain ⟨P, hp⟩ := zorn_subset A h
  have hsep : P.Pairwise (fun x y => 4 ≤ dist x y) := hp.prop
  refine ⟨P, hsep, ?_⟩
  intro x
  by_contra! hfar
  have hins : insert x P ∈ A := by
    rintro a (rfl | ha) b (rfl | hb) hne
    · exact (hne rfl).elim
    · exact (hfar b hb).le
    · rw [dist_comm]
      exact (hfar a ha).le
    · exact hsep ha hb hne
  have hmem : x ∈ P := hp.le_of_ge hins (Set.subset_insert x P) (Set.mem_insert x P)
  have absurd := hfar x hmem
  norm_num at absurd

/-- Every algebraic point of the plane is within four of a centre. At such a centre the
total weight attains R, and the 1-Lipschitz property propagates this bound. -/
theorem exists_weights {k : ℕ} {R : ℝ} (hR : 0 < R) (hR' : R < 1)
    (c : E → Fin k)
    (hc : ∀ x y : E, x ∈ Metric.ball (0 : E) R → y ∈ Metric.ball (0 : E) R →
      ‖x - y‖ = 1 → c x ≠ c y) :
    ∃ F : E → Fin k → Weight,
      (∀ x y : E, ‖x - y‖ = 1 → ∀ i, (F x i : ℝ) * (F y i : ℝ) = 0) ∧
      (∀ x y : E, total (F x) ≤ total (F y) + dist x y) ∧
      (∀ x : E, ∃ z : E, dist z x ≤ 4 ∧ ∀ y : E, R ≤ total (F y) + dist y z) := by
  classical
  obtain ⟨P, hsep, hcover⟩ := exists_packing
  have hex (x : E) : ∃ a ∈ P, ∀ b ∈ P, dist x b < R → b = a := by
    by_cases hx : ∃ b ∈ P, dist x b < R
    · obtain ⟨a, ha, hxa⟩ := hx
      refine ⟨a, ha, ?_⟩
      intro b hb hxb
      by_contra hne
      have hba := hsep hb ha hne
      have htr := dist_triangle b x a
      rw [dist_comm b x] at htr
      linarith
    · obtain ⟨a, ha, _⟩ := hcover x
      exact ⟨a, ha, fun b hb hxb => (hx ⟨b, hb, hxb⟩).elim⟩
  choose a ha huniq using hex
  let w : E → Weight := fun x =>
    ⟨max 0 (R - dist x (a x)), le_max_left _ _, max_le zero_le_one
      (by linarith only [hR', dist_nonneg (x := x) (y := a x)])⟩
  let F : E → Fin k → Weight := fun x i => if c (x-a x) = i then w x else 0
  have hs (x : E) : total (F x) = max 0 (R - dist x (a x)) := by
    unfold total
    rw [Finset.sum_eq_single (c (x - a x))]
    · simp [F, w]
    · intro j _ hj
      simp [F, Ne.symm hj]
    · simp
  have hlower (x : E) (b : E) (hb : b ∈ P) : R ≤ total (F x) + dist x b := by
    rw [hs]
    by_cases hh : dist x b < R
    · rw [huniq x b hb hh]
      linarith only [le_max_right (0 : ℝ) (R - dist x (a x))]
    · linarith only [hh, le_max_left (0 : ℝ) (R - dist x (a x))]
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x y hxy i
    by_cases hx : dist x (a x) < R
    · by_cases hy : dist y (a y) < R
      · have hsame : a x = a y := by
          by_contra hne
          have h1 := dist_triangle (a x) x (a y)
          have h2 := dist_triangle x y (a y)
          rw [dist_comm (a x) x] at h1
          rw [dist_eq_norm x y, hxy] at h2
          linarith only [h1, h2, hx, hy, hR', hsep (ha x) (ha y) hne]
        have hne := hc (x-a x) (y-a y)
          (by simpa only [Metric.mem_ball, dist_zero_right, ← dist_eq_norm] using hx)
          (by simpa only [Metric.mem_ball, dist_zero_right, ← dist_eq_norm] using hy)
          (by rw [hsame, sub_sub_sub_cancel_right, hxy])
        by_cases hi : c (x-a x) = i
        · have hj : c (y-a y) ≠ i := fun hj => hne (hi.trans hj.symm)
          simp [F, hj]
        · simp [F, hi]
      · have hz : (F y i : ℝ) = 0 := by
          simp [F, w, max_eq_left (sub_nonpos.mpr (le_of_not_gt hy))]
        rw [hz, mul_zero]
    · have hz : (F x i : ℝ) = 0 := by
        simp [F, w, max_eq_left (sub_nonpos.mpr (le_of_not_gt hx))]
      rw [hz, zero_mul]
  · intro x y
    rw [hs x]
    apply max_le
    · rw [hs y]
      exact add_nonneg (le_max_left _ _) dist_nonneg
    · have ht := dist_triangle y x (a x)
      rw [dist_comm y x] at ht
      linarith only [ht, hlower y (a x) (ha x)]
  · intro x
    obtain ⟨z, hz, hzx⟩ := hcover x
    exact ⟨z, (dist_comm z x).trans_le hzx, fun y => hlower y z hz⟩

end
end Problems.DiskFive.Transfer
