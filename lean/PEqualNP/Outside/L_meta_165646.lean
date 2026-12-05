import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165646_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165646_aux

theorem PEqualNP.Outside.L_meta_165646 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14701380862415522816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165646_aux.C0, PEqualNP.Outside.L_meta_165646_aux.fan, by decide, by decide +kernel⟩

