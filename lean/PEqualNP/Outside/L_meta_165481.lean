import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165481_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 2]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165481_aux

theorem PEqualNP.Outside.L_meta_165481 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574251046115000512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165481_aux.C0, PEqualNP.Outside.L_meta_165481_aux.fan, by decide, by decide +kernel⟩
