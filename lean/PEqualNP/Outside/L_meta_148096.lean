import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148096_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 3]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148096_aux

theorem PEqualNP.Outside.L_meta_148096 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966880889798655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148096_aux.C0, PEqualNP.Outside.L_meta_148096_aux.fan, by decide, by decide +kernel⟩
