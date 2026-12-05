import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170485_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [9, 1]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170485_aux

theorem PEqualNP.Outside.L_meta_170485 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689311430776131891 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_170485_aux.C0, PEqualNP.Outside.L_meta_170485_aux.fan, by decide, by decide +kernel⟩
