import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157010_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.not, [2]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157010_aux

theorem PEqualNP.Outside.L_meta_157010 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557642819463020543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157010_aux.C0, PEqualNP.Outside.L_meta_157010_aux.fan, by decide, by decide +kernel⟩
