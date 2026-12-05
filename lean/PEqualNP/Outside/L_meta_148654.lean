import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148654_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 7]⟩, ⟨.not, [10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148654_aux

theorem PEqualNP.Outside.L_meta_148654 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16204221895667676661 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_148654_aux.C0, PEqualNP.Outside.L_meta_148654_aux.fan, by decide, by decide +kernel⟩
