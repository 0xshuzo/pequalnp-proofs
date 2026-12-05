import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158086_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158086_aux

theorem PEqualNP.Outside.L_meta_158086 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043206386368576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158086_aux.C0, PEqualNP.Outside.L_meta_158086_aux.fan, by decide, by decide +kernel⟩
