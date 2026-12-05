import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148449_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 1]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 5]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148449_aux

theorem PEqualNP.Outside.L_meta_148449 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4268070196452786176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_148449_aux.C0, PEqualNP.Outside.L_meta_148449_aux.fan, by decide, by decide +kernel⟩
