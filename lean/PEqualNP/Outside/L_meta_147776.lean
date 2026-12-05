import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147776_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [1, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 6]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147776_aux

theorem PEqualNP.Outside.L_meta_147776 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608424273594762308 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_147776_aux.C0, PEqualNP.Outside.L_meta_147776_aux.fan, by decide, by decide +kernel⟩
