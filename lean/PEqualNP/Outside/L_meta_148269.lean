import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148269_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [10, 6]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148269_aux

theorem PEqualNP.Outside.L_meta_148269 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527603490267575219 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148269_aux.C0, PEqualNP.Outside.L_meta_148269_aux.fan, by decide, by decide +kernel⟩
