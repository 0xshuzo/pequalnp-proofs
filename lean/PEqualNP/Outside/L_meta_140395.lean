import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140395_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 5]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140395_aux

theorem PEqualNP.Outside.L_meta_140395 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361700864106168320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_140395_aux.C0, PEqualNP.Outside.L_meta_140395_aux.fan, by decide, by decide +kernel⟩
