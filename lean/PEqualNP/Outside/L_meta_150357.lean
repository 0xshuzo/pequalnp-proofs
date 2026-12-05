import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150357_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [10, 4]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150357_aux

theorem PEqualNP.Outside.L_meta_150357 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16140901064495857664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_150357_aux.C0, PEqualNP.Outside.L_meta_150357_aux.fan, by decide, by decide +kernel⟩
