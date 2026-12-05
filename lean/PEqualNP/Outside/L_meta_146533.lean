import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146533_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [10, 0]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146533_aux

theorem PEqualNP.Outside.L_meta_146533 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263505977903104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146533_aux.C0, PEqualNP.Outside.L_meta_146533_aux.fan, by decide, by decide +kernel⟩
