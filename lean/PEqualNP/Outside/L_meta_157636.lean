import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157636_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [2]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [5, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157636_aux

theorem PEqualNP.Outside.L_meta_157636 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069669588787 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_157636_aux.C0, PEqualNP.Outside.L_meta_157636_aux.fan, by decide, by decide +kernel⟩
