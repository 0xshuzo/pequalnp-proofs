import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157109_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [2]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [8, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157109_aux

theorem PEqualNP.Outside.L_meta_157109 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297794052072049288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157109_aux.C0, PEqualNP.Outside.L_meta_157109_aux.fan, by decide, by decide +kernel⟩
