import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157125_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [10, 2]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157125_aux

theorem PEqualNP.Outside.L_meta_157125 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592571150207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157125_aux.C0, PEqualNP.Outside.L_meta_157125_aux.fan, by decide, by decide +kernel⟩
