/- The measurable selector and Fubini argument adapt the corresponding steps in
   openai/math, lean/OAI/Geometry/PlaneColoring/BorelTransfer.lean at
   0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0, ../OAI/LICENSE).
   We only assume a positive sum on a measurable, sample-dependent region
   containing a disk, and select the disk centre after sampling. -/
import Problems.DiskFive.Transfer.Statement

namespace Problems.DiskFive.Transfer
noncomputable section
open MeasureTheory OAI.EuclideanFiveColor

section Selector
variable {X : Type*} [MeasurableSpace X] {k : ℕ} [NeZero k]

private def support (H : Fin k → X → ℝ) (x : X) : Finset (Fin k) :=
  Finset.univ.filter fun i => 0 < H i x

private def pick (s : Finset (Fin k)) : Fin k := if h : s.Nonempty then h.choose else 0

private def label (H : Fin k → X → ℝ) (x : X) : Fin k := pick (support H x)

private lemma label_measurable (H : Fin k → X → ℝ) (hm : ∀ i, Measurable (H i)) :
    Measurable (label H) := by
  have hs : Measurable (support H) := by
    apply measurable_finset_iff.mpr
    intro i
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
    exact measurableSet_setOfPred.mp (measurableSet_lt measurable_const (hm i))
  exact (measurable_of_countable pick).comp hs

omit [MeasurableSpace X] in
private lemma label_pos (H : Fin k → X → ℝ) (x : X) (hs : 0 < ∑ i, H i x) :
    0 < H (label H x) x := by
  have hex : ∃ i, 0 < H i x := by
    by_contra! h
    exact hs.not_ge (Finset.sum_nonpos (fun i _ => h i))
  obtain ⟨i, hi⟩ := hex
  have hn : (support H x).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hmem : label H x ∈ support H x := by
    simp only [label, pick, dif_pos hn]
    exact hn.choose_spec
  exact (Finset.mem_filter.mp hmem).2
end Selector

theorem sample_disk {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {R : ℝ} {k : ℕ} [NeZero k] (A : Set (ℂ × Ω)) (hA : MeasurableSet A)
    (hdisk : ∀ η : Ω, ∃ y : ℂ, ∀ x ∈ Metric.ball (0 : ℂ) R, (x+y, η) ∈ A)
    (H : Fin k → ℂ × Ω → ℝ) (hm : ∀ i, Measurable (H i))
    (hp : ∀ x : ℂ, ∀ᵐ η ∂μ, (x, η) ∈ A → 0 < ∑ i, H i (x, η))
    (ho : ∀ x : ℂ, ∀ u : Circle, ∀ᵐ η ∂μ,
      ∀ i, H i (x, η) * H i (x + u, η) = 0) :
    ∃ d : ℂ → Fin k, Statement.WeakOnDisk R d := by
  let c : ℂ × Ω → Fin k := label H
  have hc : Measurable c := label_measurable H hm
  let good (p : ℂ × Angles) (η : Ω) : Prop :=
    (p.1, η) ∈ A → (p.1 + direction p.2, η) ∈ A →
      c (p.1, η) ≠ c (p.1 + direction p.2, η)
  have ha (p : ℂ × Angles) : ∀ᵐ η ∂μ, good p η := by
    filter_upwards [hp p.1, hp (p.1 + direction p.2),
      ho p.1 (AddCircle.toCircle p.2)] with η h1 h2 h3
    intro hA1 hA2 he
    have hpos1 : 0 < H (c (p.1, η)) (p.1, η) := label_pos H _ (h1 hA1)
    have hpos2 : 0 < H (c (p.1 + direction p.2, η)) (p.1 + direction p.2, η) :=
      label_pos H _ (h2 hA2)
    rw [← he] at hpos2
    exact (mul_pos hpos1 hpos2).ne' (h3 _)
  have hm1 : Measurable (fun q : (ℂ × Angles) × Ω => (q.1.1, q.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hm2 : Measurable (fun q : (ℂ × Angles) × Ω => (q.1.1 + direction q.1.2, q.2)) :=
    ((measurable_fst.fst).add (direction_continuous.measurable.comp measurable_fst.snd)).prodMk
      measurable_snd
  have hg : MeasurableSet {q : (ℂ × Angles) × Ω | good q.1 q.2} := by
    unfold good
    exact (hA.preimage hm1).imp ((hA.preimage hm2).imp
      (measurableSet_eq_fun (hc.comp hm1) (hc.comp hm2)).compl)
  have hh : ∀ᵐ η ∂μ, ∀ᵐ p ∂(volume : Measure ℂ).prod angularMeasure, good p η :=
    (Measure.ae_ae_comm hg).mp (.of_forall ha)
  obtain ⟨η, hη⟩ := hh.exists
  obtain ⟨y, hy⟩ := hdisk η
  refine ⟨fun x => c (x + y, η), hc.comp ((measurable_id.add_const y).prodMk measurable_const), ?_⟩
  have htr := (measurePreserving_add_right (volume : Measure ℂ) y).prod
    (MeasurePreserving.id angularMeasure)
  filter_upwards [htr.quasiMeasurePreserving.ae hη] with p h
  intro hx hz
  change good (p.1 + y, p.2) η at h
  have h2 : (p.1 + y + direction p.2, η) ∈ A := by
    rw [add_right_comm p.1 y (direction p.2)]
    exact hy _ hz
  have h' : c (p.1 + y, η) ≠ c (p.1 + y + direction p.2, η) :=
    h (hy _ hx) h2
  simpa only [add_right_comm p.1 y (direction p.2)] using h'
end
end Problems.DiskFive.Transfer
