import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165560_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [5, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165560_aux

theorem PEqualNP.Outside.L_meta_165560 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073351659519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165560_aux.C0, PEqualNP.Outside.L_meta_165560_aux.fan, by decide, by decide +kernel⟩
