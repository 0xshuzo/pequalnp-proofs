import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158593_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [5, 11]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158593_aux

theorem PEqualNP.Outside.L_meta_158593 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70369822214455295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_158593_aux.C0, PEqualNP.Outside.L_meta_158593_aux.fan, by decide, by decide +kernel⟩
