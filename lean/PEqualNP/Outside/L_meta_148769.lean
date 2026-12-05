import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148769_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 4]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148769_aux

theorem PEqualNP.Outside.L_meta_148769 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709503488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_148769_aux.C0, PEqualNP.Outside.L_meta_148769_aux.fan, by decide, by decide +kernel⟩
