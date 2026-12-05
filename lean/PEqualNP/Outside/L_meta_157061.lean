import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157061_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157061_aux

theorem PEqualNP.Outside.L_meta_157061 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395259826621695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157061_aux.C0, PEqualNP.Outside.L_meta_157061_aux.fan, by decide, by decide +kernel⟩
