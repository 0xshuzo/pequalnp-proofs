import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143231_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [2, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143231_aux

theorem PEqualNP.Outside.L_meta_143231 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889313184906526848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_143231_aux.C0, PEqualNP.Outside.L_meta_143231_aux.fan, by decide, by decide +kernel⟩
