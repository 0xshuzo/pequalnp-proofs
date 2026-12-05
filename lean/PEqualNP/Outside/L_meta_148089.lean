import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148089_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [10, 7]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148089_aux

theorem PEqualNP.Outside.L_meta_148089 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14767528512747261120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148089_aux.C0, PEqualNP.Outside.L_meta_148089_aux.fan, by decide, by decide +kernel⟩
