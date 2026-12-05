import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158745_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.not, [5]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [10, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158745_aux

theorem PEqualNP.Outside.L_meta_158745 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17867881403895513087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_158745_aux.C0, PEqualNP.Outside.L_meta_158745_aux.fan, by decide, by decide +kernel⟩
