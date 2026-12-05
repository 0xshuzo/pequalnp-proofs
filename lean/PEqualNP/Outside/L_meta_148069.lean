import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148069_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [3, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148069_aux

theorem PEqualNP.Outside.L_meta_148069 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374827221438201856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_148069_aux.C0, PEqualNP.Outside.L_meta_148069_aux.fan, by decide, by decide +kernel⟩
