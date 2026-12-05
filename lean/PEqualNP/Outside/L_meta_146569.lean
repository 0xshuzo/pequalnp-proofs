import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146569_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [0]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146569_aux

theorem PEqualNP.Outside.L_meta_146569 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263469328039936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_146569_aux.C0, PEqualNP.Outside.L_meta_146569_aux.fan, by decide, by decide +kernel⟩
