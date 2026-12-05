import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151351_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151351_aux

theorem PEqualNP.Outside.L_meta_151351 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3688501078341464112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_151351_aux.C0, PEqualNP.Outside.L_meta_151351_aux.fan, by decide, by decide +kernel⟩
