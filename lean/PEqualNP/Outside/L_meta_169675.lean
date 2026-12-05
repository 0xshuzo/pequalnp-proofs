import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169675_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [10, 5]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169675_aux

theorem PEqualNP.Outside.L_meta_169675 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757676734803345408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_169675_aux.C0, PEqualNP.Outside.L_meta_169675_aux.fan, by decide, by decide +kernel⟩
