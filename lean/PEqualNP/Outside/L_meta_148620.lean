import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148620_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 6]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148620_aux

theorem PEqualNP.Outside.L_meta_148620 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818335358976000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148620_aux.C0, PEqualNP.Outside.L_meta_148620_aux.fan, by decide, by decide +kernel⟩
