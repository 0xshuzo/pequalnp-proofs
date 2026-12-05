import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157069_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157069_aux

theorem PEqualNP.Outside.L_meta_157069 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080880403495653130 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157069_aux.C0, PEqualNP.Outside.L_meta_157069_aux.fan, by decide, by decide +kernel⟩
