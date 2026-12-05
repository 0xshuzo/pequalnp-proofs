import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149485_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [10, 6]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149485_aux

theorem PEqualNP.Outside.L_meta_149485 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521884347116192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_149485_aux.C0, PEqualNP.Outside.L_meta_149485_aux.fan, by decide, by decide +kernel⟩
