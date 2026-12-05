import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157089_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [10, 6]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157089_aux

theorem PEqualNP.Outside.L_meta_157089 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958925821538287 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_157089_aux.C0, PEqualNP.Outside.L_meta_157089_aux.fan, by decide, by decide +kernel⟩
