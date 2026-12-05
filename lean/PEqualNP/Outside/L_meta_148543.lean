import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148543_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [2]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [10, 5]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148543_aux

theorem PEqualNP.Outside.L_meta_148543 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67571586596601855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_148543_aux.C0, PEqualNP.Outside.L_meta_148543_aux.fan, by decide, by decide +kernel⟩
