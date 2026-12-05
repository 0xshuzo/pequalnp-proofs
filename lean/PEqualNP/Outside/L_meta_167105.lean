import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167105_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167105_aux

theorem PEqualNP.Outside.L_meta_167105 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1414812757 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_167105_aux.C0, PEqualNP.Outside.L_meta_167105_aux.fan, by decide, by decide +kernel⟩
