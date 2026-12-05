import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169285_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 7]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169285_aux

theorem PEqualNP.Outside.L_meta_169285 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365019026240893132 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_169285_aux.C0, PEqualNP.Outside.L_meta_169285_aux.fan, by decide, by decide +kernel⟩
