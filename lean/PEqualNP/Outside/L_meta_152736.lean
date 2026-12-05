import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152736_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [11, 2]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152736_aux

theorem PEqualNP.Outside.L_meta_152736 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373840942092316912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_152736_aux.C0, PEqualNP.Outside.L_meta_152736_aux.fan, by decide, by decide +kernel⟩
