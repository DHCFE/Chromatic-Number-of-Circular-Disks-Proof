import Problems.DiskFive.Transfer.AlgebraicStatement
import Problems.DiskFive.Transfer.Packing
import Problems.DiskFive.OAI.Analysis.PlaneSpectrum.Basic

/-!
A closed space of weighted labels with relatively dense centres.
Near each centre the sum dominates an entire conical bump of radius R.
The translation and rotation action follows the convention in OpenAI's
PlaneSpectrum/Representations.lean (Apache-2.0, see ../OAI/LICENSE).
-/
namespace Problems.DiskFive.Transfer

noncomputable section
open OAI.PlaneFiveColor.Spectral

abbrev Labels (k : ℕ) := E → Fin k → Weight

def Independent {k : ℕ} (f : Labels k) : Prop :=
  ∀ x y : E, ‖(x : ℂ) - (y : ℂ)‖ = 1 → ∀ i, (f x i : ℝ) * (f y i : ℝ) = 0

def Controlled {k : ℕ} (f : Labels k) : Prop :=
  ∀ x y : E, total (f x) ≤ total (f y) + dist (x : ℂ) (y : ℂ)

def HasCentre {k : ℕ} (R : ℝ) (x : E) (f : Labels k) : Prop :=
  ∃ z : ℂ, dist z (x : ℂ) ≤ 4 ∧ ∀ y : E, R ≤ total (f y) + dist (y : ℂ) z

def Valid {k : ℕ} (R : ℝ) (f : Labels k) : Prop :=
  Independent f ∧ Controlled f ∧ ∀ x : E, HasCentre R x f

abbrev Space (R : ℝ) (k : ℕ) := {f : Labels k // Valid R f}

lemma total_continuous {k : ℕ} : Continuous (@total k) := by
  unfold total
  exact continuous_finsetSum _ fun i _ => continuous_subtype_val.comp (continuous_apply i)

lemma exists_space {R : ℝ} {k : ℕ} (hR : 0 < R) (hR' : R < 1)
    (c : E → Fin k) (hc : Statement.ProperOnAlgebraicDisk R c) : Nonempty (Space R k) := by
  obtain ⟨F, hF, hL, hC⟩ := exists_weights hR hR' c hc
  refine ⟨⟨F, hF, hL, ?_⟩⟩
  intro x
  obtain ⟨z, hz, hb⟩ := hC x
  exact ⟨(z : ℂ), hz, hb⟩

lemma closed_centre (R : ℝ) (k : ℕ) (x : E) :
    IsClosed {f : Labels k | HasCentre R x f} := by
  let B := Metric.closedBall (x : ℂ) (4 : ℝ)
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let C : Set (Labels k × B) :=
    {p | ∀ y : E, R ≤ total (p.1 y) + dist (y : ℂ) (p.2 : ℂ)}
  have hC : IsClosed C := by
    unfold C
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro y
    exact isClosed_le continuous_const
      ((total_continuous.comp ((continuous_apply y).comp continuous_fst)).add
        (continuous_const.dist (continuous_subtype_val.comp continuous_snd)))
  have he : {f : Labels k | HasCentre R x f} = Prod.fst '' C := by
    ext f
    constructor
    · rintro ⟨z, hz, h⟩
      exact ⟨(f, ⟨z, hz⟩), h, rfl⟩
    · rintro ⟨⟨g, z⟩, h, rfl⟩
      exact ⟨z.val, z.property, h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace C hC

lemma closed_valid (R : ℝ) (k : ℕ) : IsClosed {f : Labels k | Valid R f} := by
  have hi : IsClosed {f : Labels k | Independent f} := by
    unfold Independent
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_iInter fun i => ?_
    have he (z : E) : Continuous (fun f : Labels k => (f z i : ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply i).comp (continuous_apply z))
    exact isClosed_eq ((he x).mul (he y)) continuous_const
  have hl : IsClosed {f : Labels k | Controlled f} := by
    unfold Controlled
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
    exact isClosed_le (total_continuous.comp (continuous_apply x))
      ((total_continuous.comp (continuous_apply y)).add continuous_const)
  have hc : IsClosed {f : Labels k | ∀ x, HasCentre R x f} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (closed_centre R k)
  exact hi.inter (hl.inter hc)

instance (R : ℝ) (k : ℕ) : CompactSpace (Space R k) :=
  isCompact_iff_compactSpace.mp (closed_valid R k).isCompact

variable (R : ℝ) (k : ℕ)

def trans (a : E) (ω : Space R k) : Space R k := ⟨fun x => ω.val (x+a), by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    apply ω.property.1 (x+a) (y+a)
    change ‖(x : ℂ) + (a : ℂ) - ((y : ℂ) + (a : ℂ))‖ = 1
    rwa [add_sub_add_right_eq_sub]
  · intro x y
    have h := ω.property.2.1 (x+a) (y+a)
    change total (ω.val (x+a)) ≤ total (ω.val (y+a)) +
      dist ((x : ℂ) + (a : ℂ)) ((y : ℂ) + (a : ℂ)) at h
    rwa [dist_add_right] at h
  · intro x
    obtain ⟨z, hz, h⟩ := ω.property.2.2 (x+a)
    refine ⟨z - (a : ℂ), ?_, ?_⟩
    · change dist z ((x : ℂ) + (a : ℂ)) ≤ 4 at hz
      rw [dist_sub_eq_dist_add_left]
      exact hz
    · intro y
      rw [dist_sub_eq_dist_add_right]
      exact h (y+a)⟩

private lemma rot_dist (b : K) (x y : ℂ) :
    dist ((b.val : ℂ)*x) ((b.val : ℂ)*y) = dist x y := by
  simp only [dist_eq_norm, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]

def rotate (b : K) (ω : Space R k) : Space R k := ⟨fun x => ω.val (kCoeff b * x), by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    apply ω.property.1 (kCoeff b*x) (kCoeff b*y)
    change ‖(b.val : ℂ) * (x : ℂ) - (b.val : ℂ) * (y : ℂ)‖ = 1
    rw [← mul_sub, norm_mul, Circle.norm_coe, one_mul, h]
  · intro x y
    have hh := ω.property.2.1 (kCoeff b*x) (kCoeff b*y)
    change total (ω.val (kCoeff b*x)) ≤ total (ω.val (kCoeff b*y)) +
      dist ((b.val : ℂ) * (x : ℂ)) ((b.val : ℂ) * (y : ℂ)) at hh
    rwa [rot_dist] at hh
  · intro x
    obtain ⟨z, hz, h⟩ := ω.property.2.2 (kCoeff b*x)
    refine ⟨(b.val : ℂ)⁻¹ * z, ?_, ?_⟩
    · rw [← rot_dist b, mul_inv_cancel_left₀ (Circle.coe_ne_zero b.val)]
      exact hz
    · intro y
      rw [← rot_dist b (y : ℂ), mul_inv_cancel_left₀ (Circle.coe_ne_zero b.val)]
      exact h (kCoeff b*y)⟩

end
end Problems.DiskFive.Transfer

namespace Problems.DiskFive.Transfer
noncomputable section
open OAI.PlaneFiveColor.Spectral

/-- A measurable way to record where the total field is strictly positive,
without assigning a centre to every sample measurably. -/
def region (R : ℝ) (k : ℕ) : Set (ℂ × Space R k) :=
  {p | ∃ a : E, dist p.1 (a : ℂ) < total (p.2.val a)}

lemma region_measurable (R : ℝ) (k : ℕ) : MeasurableSet (region R k) := by
  apply IsOpen.measurableSet
  unfold region
  simp only [Set.ofPred_exists]
  apply isOpen_iUnion
  intro a
  exact isOpen_lt (continuous_fst.dist continuous_const)
    (total_continuous.comp ((continuous_apply a).comp (continuous_subtype_val.comp continuous_snd)))

lemma region_covers (hd : Dense (E : Set ℂ)) {R : ℝ} {k : ℕ} (η : Space R k) :
    ∃ y : ℂ, ∀ x ∈ Metric.ball (0 : ℂ) R, (x+y, η) ∈ region R k := by
  obtain ⟨y, _, hy⟩ := η.property.2.2 0
  refine ⟨y, ?_⟩
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  obtain ⟨a, ha, hnear⟩ := Metric.mem_closure_iff.mp (hd (x+y)) ((R-‖x‖)/2) (by linarith)
  let b : E := ⟨a, ha⟩
  refine ⟨b, ?_⟩
  have ht := dist_triangle a (x+y) y
  rw [dist_comm a (x+y), dist_add_self_left] at ht
  have hh : R ≤ total (η.val b) + dist a y := hy b
  change dist (x+y) a < total (η.val b)
  linarith only [ht, hh, hnear]

end
end Problems.DiskFive.Transfer
