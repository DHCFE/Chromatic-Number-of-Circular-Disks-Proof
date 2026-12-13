import Problems.DiskFive.Extension.Statement

/-!
Extend to the plane using half-open squares of side 1/2. The two integer
indices modulo 4 give sixteen new colors. Two squares with the same code
are either identical or separated by at least 3/2 along one coordinate.
-/
namespace Problems.DiskFive.Extension

open MeasureTheory OAI.EuclideanFiveColor Problems.DiskFive.Transfer.Statement

private def code (m n : ℤ) : Fin 20 :=
  ⟨(4 + 4 * (m % 4) + n % 4).toNat, by omega⟩

private theorem code_large (m n : ℤ) : 4 ≤ (code m n).val := by
  simp only [code]
  omega

private theorem code_eq {m n p q : ℤ} (h : code m n = code p q) :
    m % 4 = p % 4 ∧ n % 4 = q % 4 := by
  have hv := congrArg Fin.val h
  simp only [code] at hv
  omega

private noncomputable def tile (z : ℂ) : Fin 20 :=
  code ⌊2 * z.re⌋ ⌊2 * z.im⌋

private theorem tile_measurable : Measurable tile := by
  have hx : Measurable (fun z : ℂ => ⌊2 * z.re⌋) :=
    (measurable_const.mul Complex.continuous_re.measurable).floor
  have hy : Measurable (fun z : ℂ => ⌊2 * z.im⌋) :=
    (measurable_const.mul Complex.continuous_im.measurable).floor
  exact (measurable_of_countable (fun p : ℤ × ℤ => code p.1 p.2)).comp (hx.prodMk hy)

private theorem coord_close {a b : ℝ} (hab : (a - b)^2 ≤ 1)
    (hmod : ⌊2 * a⌋ % 4 = ⌊2 * b⌋ % 4) : (a - b)^2 < (1 / 2 : ℝ)^2 := by
  have lo : -1 ≤ a - b := by linarith only [hab, sq_nonneg (a - b + 1)]
  have hi : a - b ≤ 1 := by linarith only [hab, sq_nonneg (a - b - 1)]
  have ha := Int.floor_le (2 * a)
  have ha' := Int.lt_floor_add_one (2 * a)
  have hb := Int.floor_le (2 * b)
  have hb' := Int.lt_floor_add_one (2 * b)
  have ab : ⌊2 * a⌋ < ⌊2 * b⌋ + 3 := by
    exact_mod_cast (show (⌊2 * a⌋ : ℝ) < (⌊2 * b⌋ : ℝ) + 3 by
      linarith only [ha, hb', hi])
  have ba : ⌊2 * b⌋ < ⌊2 * a⌋ + 3 := by
    exact_mod_cast (show (⌊2 * b⌋ : ℝ) < (⌊2 * a⌋ : ℝ) + 3 by
      linarith only [hb, ha', lo])
  have he : ⌊2 * a⌋ = ⌊2 * b⌋ := by omega
  rw [he] at ha ha'
  exact sq_lt_sq' (by linarith only [ha, hb']) (by linarith only [hb, ha'])

private theorem tile_proper {x y : ℂ} (hunit : ‖x - y‖ = 1) : tile x ≠ tile y := by
  intro he
  obtain ⟨hx, hy⟩ := code_eq he
  have hs : (x.re - y.re)^2 + (x.im - y.im)^2 = 1 := by
    have h := Complex.normSq_eq_norm_sq (x - y)
    rw [hunit, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h
    linarith only [h]
  have hr := coord_close (by linarith only [hs, sq_nonneg (x.im - y.im)]) hx
  have hi := coord_close (by linarith only [hs, sq_nonneg (x.re - y.re)]) hy
  linarith only [hr, hi, hs]

private theorem cast_ne_tile (i : Fin 4) (z : ℂ) :
    Fin.castLE (by decide : 4 ≤ 20) i ≠ tile z := by
  intro he
  have hv := congrArg Fin.val he
  rw [Fin.val_castLE] at hv
  have ht : 4 ≤ (tile z).val := code_large _ _
  exact (Nat.not_le_of_lt i.isLt) (hv.symm ▸ ht)

/-- A Borel extension preserving the original labels on exactly the disk. -/
theorem ExtendReserved : Statement.ExtendReserved := by
  classical
  intro R d hd
  let c (z : ℂ) : Fin 20 := if z ∈ Metric.ball (0 : ℂ) R then
    Fin.castLE (by decide : 4 ≤ 20) (d z) else tile z
  have hc : Measurable c := Measurable.ite measurableSet_ball
    ((measurable_of_finite (Fin.castLE (by decide : 4 ≤ 20))).comp hd.1) tile_measurable
  refine ⟨c, hc, ⟨hc.aemeasurable, ?_⟩, ?_, ?_⟩
  · filter_upwards [hd.2] with p hp
    by_cases hx : p.1 ∈ Metric.ball (0 : ℂ) R <;>
      by_cases hy : p.1 + direction p.2 ∈ Metric.ball (0 : ℂ) R <;>
      simp only [c, hx, hy, if_true, if_false]
    · exact (Fin.castLE_injective _).ne (hp hx hy)
    · exact cast_ne_tile _ _
    · exact (cast_ne_tile _ _).symm
    · exact tile_proper (by simp)
  · intro z hz
    exact if_pos hz
  · intro z hz
    simp only [c, if_neg hz]
    exact code_large _ _

/-- Restricting to a disk and allowing sixteen extra colors outside it
lets one apply global weak-coloring lemmas to the extended coloring. -/
theorem ExtendWeak : Statement.ExtendWeak := by
  intro R d hd
  obtain ⟨c, hc, hw, he, _⟩ := ExtendReserved R d hd
  exact ⟨c, hc, hw, he⟩

end Problems.DiskFive.Extension
