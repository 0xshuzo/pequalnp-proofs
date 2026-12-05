import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165713_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.not, [2]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165713_aux

theorem PEqualNP.Outside.L_meta_165713 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14620201822974207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165713_aux.C0, PEqualNP.Outside.L_meta_165713_aux.fan, by decide, by decide +kernel⟩

