import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171337_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171337_aux

theorem PEqualNP.Outside.L_meta_171337 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47851477053158331 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_171337_aux.C0, PEqualNP.Outside.L_meta_171337_aux.fan, by decide, by decide +kernel⟩

