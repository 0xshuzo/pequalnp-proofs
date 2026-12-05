import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145520_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 2]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145520_aux

theorem PEqualNP.Outside.L_meta_145520 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446446041633845488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_145520_aux.C0, PEqualNP.Outside.L_meta_145520_aux.fan, by decide, by decide +kernel⟩
