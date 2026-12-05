import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147784_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 2]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147784_aux

theorem PEqualNP.Outside.L_meta_147784 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787196166140608576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_147784_aux.C0, PEqualNP.Outside.L_meta_147784_aux.fan, by decide, by decide +kernel⟩
