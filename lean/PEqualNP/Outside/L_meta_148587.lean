import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148587_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148587_aux

theorem PEqualNP.Outside.L_meta_148587 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838113390167388400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_148587_aux.C0, PEqualNP.Outside.L_meta_148587_aux.fan, by decide, by decide +kernel⟩
