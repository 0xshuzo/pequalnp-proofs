import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165199_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [10, 2]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165199_aux

theorem PEqualNP.Outside.L_meta_165199 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361623682793914560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165199_aux.C0, PEqualNP.Outside.L_meta_165199_aux.fan, by decide, by decide +kernel⟩

