import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157100_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157100_aux

theorem PEqualNP.Outside.L_meta_157100 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14468034567602176000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157100_aux.C0, PEqualNP.Outside.L_meta_157100_aux.fan, by decide, by decide +kernel⟩
