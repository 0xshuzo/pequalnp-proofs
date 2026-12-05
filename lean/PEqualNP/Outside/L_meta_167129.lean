import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167129_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [1, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167129_aux

theorem PEqualNP.Outside.L_meta_167129 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10199814252471846149 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_167129_aux.C0, PEqualNP.Outside.L_meta_167129_aux.fan, by decide, by decide +kernel⟩
