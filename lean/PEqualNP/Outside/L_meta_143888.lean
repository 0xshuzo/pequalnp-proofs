import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143888_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [6, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143888_aux

theorem PEqualNP.Outside.L_meta_143888 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699749188032266239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_143888_aux.C0, PEqualNP.Outside.L_meta_143888_aux.fan, by decide, by decide +kernel⟩
