import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171241_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171241_aux

theorem PEqualNP.Outside.L_meta_171241 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744009016668160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_171241_aux.C0, PEqualNP.Outside.L_meta_171241_aux.fan, by decide, by decide +kernel⟩
