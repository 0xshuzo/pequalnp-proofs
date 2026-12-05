import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158103_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.not, [3]⟩, ⟨.not, [5]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158103_aux

theorem PEqualNP.Outside.L_meta_158103 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446482389942075647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158103_aux.C0, PEqualNP.Outside.L_meta_158103_aux.fan, by decide, by decide +kernel⟩
