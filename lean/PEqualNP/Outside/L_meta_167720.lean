import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167720_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [2]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 3]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167720_aux

theorem PEqualNP.Outside.L_meta_167720 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379189048490131215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_167720_aux.C0, PEqualNP.Outside.L_meta_167720_aux.fan, by decide, by decide +kernel⟩
