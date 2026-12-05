import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165157_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [5, 3]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165157_aux

theorem PEqualNP.Outside.L_meta_165157 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18429010878666950848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165157_aux.C0, PEqualNP.Outside.L_meta_165157_aux.fan, by decide, by decide +kernel⟩

