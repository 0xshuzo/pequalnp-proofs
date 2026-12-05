import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158544_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 1]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 5]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158544_aux

theorem PEqualNP.Outside.L_meta_158544 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472609774690893824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158544_aux.C0, PEqualNP.Outside.L_meta_158544_aux.fan, by decide, by decide +kernel⟩
