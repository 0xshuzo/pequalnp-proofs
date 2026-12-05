import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165656_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165656_aux

theorem PEqualNP.Outside.L_meta_165656 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777217511735488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165656_aux.C0, PEqualNP.Outside.L_meta_165656_aux.fan, by decide, by decide +kernel⟩

