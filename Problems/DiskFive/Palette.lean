import Problems.DiskFive.PaletteStatement

/-!
The checked finite cases use kernel reduction over the sixteen possible
palettes. No external decision procedure is invoked.
-/
namespace Problems.DiskFive.Palette

open PaletteStatement

theorem Room : PaletteStatement.Room := by
  intro p a b hab ha hb
  have hd : Disjoint p ({a,b} : PaletteStatement.Palette) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
    rcases hc' with rfl | rfl
    · exact ha hc
    · exact hb hc
  have h := Finset.card_le_univ (p ∪ {a,b})
  rw [Finset.card_union_of_disjoint hd] at h
  simp [hab] at h
  omega

theorem TriangleRule : PaletteStatement.TriangleRule := by
  unfold PaletteStatement.TriangleRule
  decide

theorem SquareRule : PaletteStatement.SquareRule := by
  unfold PaletteStatement.SquareRule
  decide

set_option maxHeartbeats 2000000 in
theorem CrossingRule : PaletteStatement.CrossingRule := by
  unfold PaletteStatement.CrossingRule
  decide

private theorem forced_same {X Y p q : PaletteStatement.Palette}
    (h : ∀ i : Color, i ∈ X ∨ i ∈ Y) (hp : p = X ∨ p = Y)
    (hq : q = X ∨ q = Y) (hs : Spare p q) : p = q := by
  obtain ⟨i, hi, hj⟩ := hs
  rcases hp with rfl | rfl <;> rcases hq with he | he
  · exact he.symm
  · exact ((h i).elim hi (by simpa only [he] using hj)).elim
  · exact ((h i).elim (by simpa only [he] using hj) hi).elim
  · exact he.symm

theorem EndpointRule : PaletteStatement.EndpointRule := by
  intro X Y hx hy h a b u v ha hb hu hv hab hav hbu hd
  have hab' := forced_same h ha hb hab
  have hav' := forced_same h ha hv hav
  have hbu' := forced_same h hb hu hbu
  have he : u = v := hbu'.symm.trans (hab'.symm.trans hav')
  have hn : u.Nonempty := hu.elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy)
  obtain ⟨i, hi⟩ := hn
  exact Finset.disjoint_left.mp hd hi (he ▸ hi)

end Problems.DiskFive.Palette
