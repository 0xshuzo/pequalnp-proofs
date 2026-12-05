import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143479_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143479_aux

theorem PEqualNP.Outside.L_meta_143479 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709420541 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_143479_aux.C0, PEqualNP.Outside.L_meta_143479_aux.fan, by decide, by decide +kernel⟩
