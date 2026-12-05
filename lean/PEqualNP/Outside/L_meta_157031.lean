import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157031_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157031_aux

theorem PEqualNP.Outside.L_meta_157031 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527612320433963008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157031_aux.C0, PEqualNP.Outside.L_meta_157031_aux.fan, by decide, by decide +kernel⟩
