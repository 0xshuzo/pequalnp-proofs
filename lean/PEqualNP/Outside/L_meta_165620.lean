import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165620_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [11, 1]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165620_aux

theorem PEqualNP.Outside.L_meta_165620 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395255532454092 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165620_aux.C0, PEqualNP.Outside.L_meta_165620_aux.fan, by decide, by decide +kernel⟩
