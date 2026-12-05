import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149456_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [2, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 5]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149456_aux

theorem PEqualNP.Outside.L_meta_149456 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230005030222561280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_149456_aux.C0, PEqualNP.Outside.L_meta_149456_aux.fan, by decide, by decide +kernel⟩
