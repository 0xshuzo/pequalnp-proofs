import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171256_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [11, 0]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171256_aux

theorem PEqualNP.Outside.L_meta_171256 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2450145114838969002 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171256_aux.C0, PEqualNP.Outside.L_meta_171256_aux.fan, by decide, by decide +kernel⟩
