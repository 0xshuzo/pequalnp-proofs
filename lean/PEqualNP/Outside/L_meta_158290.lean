import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158290_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158290_aux

theorem PEqualNP.Outside.L_meta_158290 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67834434315943695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158290_aux.C0, PEqualNP.Outside.L_meta_158290_aux.fan, by decide, by decide +kernel⟩
