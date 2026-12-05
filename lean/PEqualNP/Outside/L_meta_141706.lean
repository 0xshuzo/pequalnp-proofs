import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141706_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [8, 6]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141706_aux

theorem PEqualNP.Outside.L_meta_141706 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446639210482933920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_141706_aux.C0, PEqualNP.Outside.L_meta_141706_aux.fan, by decide, by decide +kernel⟩
