import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151889_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [2]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151889_aux

theorem PEqualNP.Outside.L_meta_151889 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958926089977839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_151889_aux.C0, PEqualNP.Outside.L_meta_151889_aux.fan, by decide, by decide +kernel⟩
