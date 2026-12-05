import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146504_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 2]⟩, ⟨.not, [10]⟩, ⟨.and, [4, 11]⟩, ⟨.and, [12, 8]⟩, ⟨.not, [13]⟩], 14⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146504_aux

theorem PEqualNP.Outside.L_meta_146504 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365880162905751551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  exact ⟨PEqualNP.Outside.L_meta_146504_aux.C0, PEqualNP.Outside.L_meta_146504_aux.fan, by decide, by decide +kernel⟩
