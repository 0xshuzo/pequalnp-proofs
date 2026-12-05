import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154713_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 5]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154713_aux

theorem PEqualNP.Outside.L_meta_154713 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070354059263 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_154713_aux.C0, PEqualNP.Outside.L_meta_154713_aux.fan, by decide, by decide +kernel⟩
