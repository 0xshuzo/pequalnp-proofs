import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156438_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [2, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156438_aux

theorem PEqualNP.Outside.L_meta_156438 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085120253746159391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_156438_aux.C0, PEqualNP.Outside.L_meta_156438_aux.fan, by decide, by decide +kernel⟩
