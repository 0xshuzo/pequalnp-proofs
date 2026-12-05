import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145558_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145558_aux

theorem PEqualNP.Outside.L_meta_145558 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (365072220415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_145558_aux.C0, PEqualNP.Outside.L_meta_145558_aux.fan, by decide, by decide +kernel⟩
