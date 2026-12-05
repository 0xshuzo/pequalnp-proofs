import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146459_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146459_aux

theorem PEqualNP.Outside.L_meta_146459 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961135427775712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_146459_aux.C0, PEqualNP.Outside.L_meta_146459_aux.fan, by decide, by decide +kernel⟩
