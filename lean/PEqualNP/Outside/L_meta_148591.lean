import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148591_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148591_aux

theorem PEqualNP.Outside.L_meta_148591 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17938111028311140352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148591_aux.C0, PEqualNP.Outside.L_meta_148591_aux.fan, by decide, by decide +kernel⟩
