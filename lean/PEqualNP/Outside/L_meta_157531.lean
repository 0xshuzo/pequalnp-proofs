import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157531_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [10, 1]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157531_aux

theorem PEqualNP.Outside.L_meta_157531 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757451480089558988 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_157531_aux.C0, PEqualNP.Outside.L_meta_157531_aux.fan, by decide, by decide +kernel⟩
