import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154725_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [2]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [11, 0]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154725_aux

theorem PEqualNP.Outside.L_meta_154725 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659618186118823850 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_154725_aux.C0, PEqualNP.Outside.L_meta_154725_aux.fan, by decide, by decide +kernel⟩
