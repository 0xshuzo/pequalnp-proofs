import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171105_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [11, 2]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171105_aux

theorem PEqualNP.Outside.L_meta_171105 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744030759878647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171105_aux.C0, PEqualNP.Outside.L_meta_171105_aux.fan, by decide, by decide +kernel⟩
