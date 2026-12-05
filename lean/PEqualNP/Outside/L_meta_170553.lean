import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170553_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [10, 0]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170553_aux

theorem PEqualNP.Outside.L_meta_170553 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374667787973951487 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_170553_aux.C0, PEqualNP.Outside.L_meta_170553_aux.fan, by decide, by decide +kernel⟩
