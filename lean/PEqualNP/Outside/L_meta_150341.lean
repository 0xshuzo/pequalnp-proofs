import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150341_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [11, 2]⟩, ⟨.or, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150341_aux

theorem PEqualNP.Outside.L_meta_150341 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043209484955888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_150341_aux.C0, PEqualNP.Outside.L_meta_150341_aux.fan, by decide, by decide +kernel⟩
