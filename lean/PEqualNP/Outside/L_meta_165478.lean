import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165478_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165478_aux

theorem PEqualNP.Outside.L_meta_165478 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757451553104002816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165478_aux.C0, PEqualNP.Outside.L_meta_165478_aux.fan, by decide, by decide +kernel⟩
