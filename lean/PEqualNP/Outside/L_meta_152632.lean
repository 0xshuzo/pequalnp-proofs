import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152632_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [2]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152632_aux

theorem PEqualNP.Outside.L_meta_152632 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14987926577172434895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_152632_aux.C0, PEqualNP.Outside.L_meta_152632_aux.fan, by decide, by decide +kernel⟩
