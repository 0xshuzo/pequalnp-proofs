import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148433_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [5, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148433_aux

theorem PEqualNP.Outside.L_meta_148433 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641477180294405 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148433_aux.C0, PEqualNP.Outside.L_meta_148433_aux.fan, by decide, by decide +kernel⟩
