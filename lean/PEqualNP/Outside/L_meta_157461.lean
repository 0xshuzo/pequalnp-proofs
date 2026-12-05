import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157461_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157461_aux

theorem PEqualNP.Outside.L_meta_157461 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723905303856084224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157461_aux.C0, PEqualNP.Outside.L_meta_157461_aux.fan, by decide, by decide +kernel⟩
