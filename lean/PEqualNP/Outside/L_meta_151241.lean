import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151241_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151241_aux

theorem PEqualNP.Outside.L_meta_151241 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57421719882694656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_151241_aux.C0, PEqualNP.Outside.L_meta_151241_aux.fan, by decide, by decide +kernel⟩
