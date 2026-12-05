import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158124_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [0]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [11, 4]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158124_aux

theorem PEqualNP.Outside.L_meta_158124 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (998954692578705408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158124_aux.C0, PEqualNP.Outside.L_meta_158124_aux.fan, by decide, by decide +kernel⟩
