import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171204_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171204_aux

theorem PEqualNP.Outside.L_meta_171204 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603011047168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171204_aux.C0, PEqualNP.Outside.L_meta_171204_aux.fan, by decide, by decide +kernel⟩
