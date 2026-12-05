import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165240_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [3]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165240_aux

theorem PEqualNP.Outside.L_meta_165240 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771750701759119600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165240_aux.C0, PEqualNP.Outside.L_meta_165240_aux.fan, by decide, by decide +kernel⟩

