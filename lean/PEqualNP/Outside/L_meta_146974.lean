import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146974_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 3]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146974_aux

theorem PEqualNP.Outside.L_meta_146974 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72058693801217792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146974_aux.C0, PEqualNP.Outside.L_meta_146974_aux.fan, by decide, by decide +kernel⟩
