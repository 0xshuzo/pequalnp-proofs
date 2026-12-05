import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148110_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148110_aux

theorem PEqualNP.Outside.L_meta_148110 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214291247104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148110_aux.C0, PEqualNP.Outside.L_meta_148110_aux.fan, by decide, by decide +kernel⟩
