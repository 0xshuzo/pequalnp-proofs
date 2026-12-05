import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158061_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [9, 6]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [11, 4]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158061_aux

theorem PEqualNP.Outside.L_meta_158061 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603026497536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158061_aux.C0, PEqualNP.Outside.L_meta_158061_aux.fan, by decide, by decide +kernel⟩
