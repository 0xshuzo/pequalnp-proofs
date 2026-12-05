import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143469_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.or, [3, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 6]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143469_aux

theorem PEqualNP.Outside.L_meta_143469 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9570295237050368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_143469_aux.C0, PEqualNP.Outside.L_meta_143469_aux.fan, by decide, by decide +kernel⟩
