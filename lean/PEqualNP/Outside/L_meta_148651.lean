import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148651_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [11, 0]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148651_aux

theorem PEqualNP.Outside.L_meta_148651 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297266286457030792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_148651_aux.C0, PEqualNP.Outside.L_meta_148651_aux.fan, by decide, by decide +kernel⟩
