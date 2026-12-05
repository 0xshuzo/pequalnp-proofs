import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150712_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150712_aux

theorem PEqualNP.Outside.L_meta_150712 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073418702848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_150712_aux.C0, PEqualNP.Outside.L_meta_150712_aux.fan, by decide, by decide +kernel⟩
