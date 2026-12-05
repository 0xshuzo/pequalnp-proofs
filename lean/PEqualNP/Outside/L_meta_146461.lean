import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146461_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146461_aux

theorem PEqualNP.Outside.L_meta_146461 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441827062003959808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_146461_aux.C0, PEqualNP.Outside.L_meta_146461_aux.fan, by decide, by decide +kernel⟩
