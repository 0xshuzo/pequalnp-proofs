import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171195_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171195_aux

theorem PEqualNP.Outside.L_meta_171195 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5562235293455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_171195_aux.C0, PEqualNP.Outside.L_meta_171195_aux.fan, by decide, by decide +kernel⟩
