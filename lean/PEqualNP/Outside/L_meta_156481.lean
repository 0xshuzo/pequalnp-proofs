import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156481_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156481_aux

theorem PEqualNP.Outside.L_meta_156481 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574251045357040435 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_156481_aux.C0, PEqualNP.Outside.L_meta_156481_aux.fan, by decide, by decide +kernel⟩
