import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143094_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 0]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143094_aux

theorem PEqualNP.Outside.L_meta_143094 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641735351872170 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_143094_aux.C0, PEqualNP.Outside.L_meta_143094_aux.fan, by decide, by decide +kernel⟩
