import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140763_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 6]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140763_aux

theorem PEqualNP.Outside.L_meta_140763 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757319612567650304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_140763_aux.C0, PEqualNP.Outside.L_meta_140763_aux.fan, by decide, by decide +kernel⟩
