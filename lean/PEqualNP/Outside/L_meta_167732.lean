import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167732_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 0]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167732_aux

theorem PEqualNP.Outside.L_meta_167732 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914691152302417 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_167732_aux.C0, PEqualNP.Outside.L_meta_167732_aux.fan, by decide, by decide +kernel⟩
