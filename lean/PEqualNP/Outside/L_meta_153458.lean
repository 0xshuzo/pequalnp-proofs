import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153458_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153458_aux

theorem PEqualNP.Outside.L_meta_153458 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9187201949896802303 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_153458_aux.C0, PEqualNP.Outside.L_meta_153458_aux.fan, by decide, by decide +kernel⟩
