import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140365_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 4]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140365_aux

theorem PEqualNP.Outside.L_meta_140365 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446709718266142912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_140365_aux.C0, PEqualNP.Outside.L_meta_140365_aux.fan, by decide, by decide +kernel⟩
