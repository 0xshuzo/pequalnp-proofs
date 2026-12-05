import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157561_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [5, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157561_aux

theorem PEqualNP.Outside.L_meta_157561 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12259548782777073664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_157561_aux.C0, PEqualNP.Outside.L_meta_157561_aux.fan, by decide, by decide +kernel⟩
