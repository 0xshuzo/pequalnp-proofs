import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165197_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165197_aux

theorem PEqualNP.Outside.L_meta_165197 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1125899906842624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165197_aux.C0, PEqualNP.Outside.L_meta_165197_aux.fan, by decide, by decide +kernel⟩

