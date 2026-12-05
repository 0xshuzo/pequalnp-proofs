import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148429_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148429_aux

theorem PEqualNP.Outside.L_meta_148429 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723728832255972727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148429_aux.C0, PEqualNP.Outside.L_meta_148429_aux.fan, by decide, by decide +kernel⟩
