import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149674_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [10, 7]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149674_aux

theorem PEqualNP.Outside.L_meta_149674 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709551356 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_149674_aux.C0, PEqualNP.Outside.L_meta_149674_aux.fan, by decide, by decide +kernel⟩
