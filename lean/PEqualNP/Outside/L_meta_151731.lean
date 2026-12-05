import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151731_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151731_aux

theorem PEqualNP.Outside.L_meta_151731 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441953411351902954 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_151731_aux.C0, PEqualNP.Outside.L_meta_151731_aux.fan, by decide, by decide +kernel⟩
