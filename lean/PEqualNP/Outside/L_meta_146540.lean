import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146540_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146540_aux

theorem PEqualNP.Outside.L_meta_146540 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72057594037862400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_146540_aux.C0, PEqualNP.Outside.L_meta_146540_aux.fan, by decide, by decide +kernel⟩
