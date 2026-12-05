import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165561_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [11, 4]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165561_aux

theorem PEqualNP.Outside.L_meta_165561 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11791268252131459072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165561_aux.C0, PEqualNP.Outside.L_meta_165561_aux.fan, by decide, by decide +kernel⟩
