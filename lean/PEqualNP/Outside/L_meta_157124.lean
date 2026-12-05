import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157124_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩, ⟨.not, [5]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157124_aux

theorem PEqualNP.Outside.L_meta_157124 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4294965496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157124_aux.C0, PEqualNP.Outside.L_meta_157124_aux.fan, by decide, by decide +kernel⟩
