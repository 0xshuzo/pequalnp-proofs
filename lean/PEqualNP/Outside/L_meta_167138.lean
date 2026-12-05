import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167138_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167138_aux

theorem PEqualNP.Outside.L_meta_167138 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (60709362794495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_167138_aux.C0, PEqualNP.Outside.L_meta_167138_aux.fan, by decide, by decide +kernel⟩
