import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154041_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [5, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 6]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 3]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154041_aux

theorem PEqualNP.Outside.L_meta_154041 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379189048505860080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_154041_aux.C0, PEqualNP.Outside.L_meta_154041_aux.fan, by decide, by decide +kernel⟩
