import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169479_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 1]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169479_aux

theorem PEqualNP.Outside.L_meta_169479 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14756269341880667328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_169479_aux.C0, PEqualNP.Outside.L_meta_169479_aux.fan, by decide, by decide +kernel⟩
