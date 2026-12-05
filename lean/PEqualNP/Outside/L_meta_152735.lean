import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152735_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [2]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152735_aux

theorem PEqualNP.Outside.L_meta_152735 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18376937210156353287 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_152735_aux.C0, PEqualNP.Outside.L_meta_152735_aux.fan, by decide, by decide +kernel⟩
