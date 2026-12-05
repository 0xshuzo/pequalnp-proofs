import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157041_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157041_aux

theorem PEqualNP.Outside.L_meta_157041 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14700030657855029247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_157041_aux.C0, PEqualNP.Outside.L_meta_157041_aux.fan, by decide, by decide +kernel⟩
