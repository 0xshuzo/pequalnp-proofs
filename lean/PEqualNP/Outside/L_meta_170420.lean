import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170420_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 8]⟩, ⟨.or, [9, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170420_aux

theorem PEqualNP.Outside.L_meta_170420 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084954926466375855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_170420_aux.C0, PEqualNP.Outside.L_meta_170420_aux.fan, by decide, by decide +kernel⟩
