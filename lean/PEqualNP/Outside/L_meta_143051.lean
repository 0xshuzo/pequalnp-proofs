import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143051_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143051_aux

theorem PEqualNP.Outside.L_meta_143051 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779556478156 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_143051_aux.C0, PEqualNP.Outside.L_meta_143051_aux.fan, by decide, by decide +kernel⟩
