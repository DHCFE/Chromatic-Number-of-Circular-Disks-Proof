import Problems.DiskFive.Forest.Statement
import Problems.DiskFive.Palette

/-!
Finite combinatorics of the four-color transition graph.
The enumeration of short simple cycles is adapted from
OAI/Geometry/PlaneColoring/CyclicCore.lean, `cycle_standard_permutation`
(Apache-2.0, see ../OAI/README.md), specialized to four labels.
-/

namespace Problems.DiskFive.Forest

open PaletteStatement

lemma short_cycle {G : SimpleGraph Color} {v : Color}
    {p : G.Walk v v} (hp : p.IsCycle) : ∃ e : Equiv.Perm Color,
    (G.Adj (e 0) (e 1) ∧ G.Adj (e 1) (e 2) ∧ G.Adj (e 2) (e 0)) ∨
    (G.Adj (e 0) (e 1) ∧ G.Adj (e 1) (e 2) ∧ G.Adj (e 2) (e 3) ∧ G.Adj (e 3) (e 0)) := by
  have hl := hp.three_le_length
  have hinj : Function.Injective (fun i : Fin p.length => p.getVert i) := by
    intro i j h
    apply Fin.ext
    exact hp.getVert_injOn' (by change i.val ≤ p.length - 1; omega)
      (by change j.val ≤ p.length - 1; omega) h
  have hle : p.length ≤ 4 := by
    simpa only [Color, Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hle)
    (fun i : Fin p.length => p.getVert i) (Fin.castLE_injective hle) hinj
  have hem (n : ℕ) (hn : n < p.length) : e ⟨n,lt_of_lt_of_le hn hle⟩ = p.getVert n := he ⟨n,hn⟩
  have h0 : e 0 = p.getVert 0 := hem 0 (by omega)
  have h1 : e 1 = p.getVert 1 := hem 1 (by omega)
  have h2 : e 2 = p.getVert 2 := hem 2 (by omega)
  have h01 : G.Adj (e 0) (e 1) := by rw [h0, h1]; exact p.adj_getVert_succ (by omega)
  have h12 : G.Adj (e 1) (e 2) := by rw [h1, h2]; exact p.adj_getVert_succ (by omega)
  refine ⟨e, ?_⟩
  rcases (by omega : p.length = 3 ∨ p.length = 4) with hL | hL
  · left
    refine ⟨h01, h12, ?_⟩
    have h20 := p.adj_getVert_succ (i := 2) (by omega)
    have hlast : p.getVert 3 = p.getVert 0 := by
      simpa only [hL, SimpleGraph.Walk.getVert_zero] using p.getVert_length
    rwa [hlast, ← h2, ← h0] at h20
  · right
    have h3 : e 3 = p.getVert 3 := hem 3 (by omega)
    refine ⟨h01, h12, ?_, ?_⟩
    · rw [h2, h3]; exact p.adj_getVert_succ (by omega)
    · have h30 := p.adj_getVert_succ (i := 3) (by omega)
      have hlast : p.getVert 4 = p.getVert 0 := by
        simpa only [hL, SimpleGraph.Walk.getVert_zero] using p.getVert_length
      rwa [hlast, ← h3, ← h0] at h30

private lemma avoid_relabel (e : Equiv.Perm Color) (p : Palette) (i j : Color)
    (h : ¬p ⊆ {e i,e j}) : ¬p.image e.symm ⊆ {i,j} := by
  intro h'
  apply h
  intro k hk
  have hk' := h' (Finset.mem_image_of_mem e.symm hk)
  simp only [Finset.mem_insert, Finset.mem_singleton, Equiv.symm_apply_eq] at hk' ⊢
  exact hk'

lemma triangle_palette (e : Equiv.Perm Color) (p : Palette) (h : p.card ≤ 2)
    (h01 : ¬p ⊆ {e 0,e 1}) (h12 : ¬p ⊆ {e 1,e 2}) (h20 : ¬p ⊆ {e 2,e 0}) :
    e 3 ∈ p := by
  have hr : (p.image e.symm).card ≤ 2 := Finset.card_image_le.trans h
  have hl := Palette.TriangleRule _ hr (avoid_relabel e p 0 1 h01)
    (avoid_relabel e p 1 2 h12) (avoid_relabel e p 2 0 h20)
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hl
  rwa [← he, Equiv.apply_symm_apply]

lemma square_palette (e : Equiv.Perm Color) (p : Palette) (h : p.card ≤ 2)
    (h01 : ¬p ⊆ {e 0,e 1}) (h12 : ¬p ⊆ {e 1,e 2})
    (h23 : ¬p ⊆ {e 2,e 3}) (h30 : ¬p ⊆ {e 3,e 0}) :
    p = {e 0,e 2} ∨ p = {e 1,e 3} := by
  have hr : (p.image e.symm).card ≤ 2 := Finset.card_image_le.trans h
  rcases Palette.SquareRule _ hr (avoid_relabel e p 0 1 h01)
      (avoid_relabel e p 1 2 h12) (avoid_relabel e p 2 3 h23) (avoid_relabel e p 3 0 h30)
      with he | he
  · left
    simpa [Finset.image_image] using congrArg (Finset.image e) he
  · right
    simpa [Finset.image_image] using congrArg (Finset.image e) he

lemma square_split (e : Equiv.Perm Color) : Split {e 0,e 2} {e 1,e 3} := by
  refine ⟨⟨e 0, by simp⟩, ⟨e 1, by simp⟩, ?_, ?_⟩
  · simp [Finset.disjoint_left]
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    fin_cases j <;> simp


/-- Both palettes meet each side of a split. Avoiding a crossing
edge at both ends leaves just the other crossing and its complement. -/
def TakesBoth (X Y p : Palette) : Prop :=
  (∃ i ∈ p, i ∈ X) ∧ (∃ i ∈ p, i ∈ Y)

private lemma alternative {p : Palette} {a b c d : Color} (h : Split {a,b} {c,d})
    (hp : ¬p ⊆ {a,c}) : b ∈ p ∨ d ∈ p := by
  by_contra hn
  apply hp
  intro i hi
  have hi' := h.2.2.2 i
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi' ⊢
  rcases hi' with (rfl|rfl)|(rfl|rfl)
  · exact Or.inl rfl
  · exact (hn (.inl hi)).elim
  · exact Or.inr rfl
  · exact (hn (.inr hi)).elim

private lemma crossing_member {p : Palette} {a b : Color}
    (hp : ∃ i ∈ p, i ∈ ({a,b} : Palette)) : a ∈ p ∨ b ∈ p := by
  obtain ⟨i, hi, hi'⟩ := hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
  rcases hi' with rfl|rfl
  · exact Or.inl hi
  · exact Or.inr hi

private lemma crossing_once {p q : Palette} {a b c d : Color} (h : Split {a,b} {c,d})
    (hp : TakesBoth {a,b} {c,d} p) (hq : TakesBoth {a,b} {c,d} q)
    (hd : Disjoint p q) (ha : ¬q ⊆ {a,c}) (hb : b ∈ p) :
    p = {b,c} ∧ q = {a,d} := by
  have hbq := Finset.disjoint_left.mp hd hb
  have had := (alternative h ha).resolve_left hbq
  have hdp := Finset.disjoint_left.mp hd.symm had
  have hac := (crossing_member hp.2).resolve_right hdp
  have hcq := Finset.disjoint_left.mp hd hac
  have haa := (crossing_member hq.1).resolve_right hbq
  have hap := Finset.disjoint_left.mp hd.symm haa
  constructor
  · ext i
    have hi := h.2.2.2 i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    grind
  · ext i
    have hi := h.2.2.2 i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    grind

lemma crossing_palette {p q : Palette} {a b c d : Color} (h : Split {a,b} {c,d})
    (hp : TakesBoth {a,b} {c,d} p) (hq : TakesBoth {a,b} {c,d} q)
    (hd : Disjoint p q) (hp' : ¬p ⊆ {a,c}) (hq' : ¬q ⊆ {a,c}) :
    p = {b,c} ∨ p = {a,d} := by
  by_cases hb : b ∈ p
  · exact .inl (crossing_once h hp hq hd hq' hb).1
  · have hdp := (alternative h hp').resolve_left hb
    have hbq := (alternative h hq').resolve_right (Finset.disjoint_left.mp hd hdp)
    exact .inr (crossing_once h hq hp hd.symm hp' hbq).2

lemma crossing_split {a b c d : Color} (hab : a ≠ b) (hcd : c ≠ d)
    (h : Split {a,b} {c,d}) : Split {b,c} {a,d} := by
  refine ⟨⟨b, by simp⟩, ⟨a, by simp⟩, ?_, ?_⟩
  · have hd := Finset.disjoint_left.mp h.2.2.1
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'
    have hbd : b ≠ d := fun h => hd (a := b) (by simp) (by simp [h])
    have hca : c ≠ a := fun h => hd (a := c) (by simp [h]) (by simp)
    grind
  · intro i
    have hi := h.2.2.2 i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    tauto

lemma pair_reorder {i a b : Color} (hi : i ∈ ({a,b} : Palette)) (hab : a ≠ b) :
    ∃ j, i ≠ j ∧ ({a,b} : Palette) = {i,j} := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact ⟨b,hab,rfl⟩
  · exact ⟨a,Ne.symm hab,Finset.pair_comm _ _⟩

end Problems.DiskFive.Forest
