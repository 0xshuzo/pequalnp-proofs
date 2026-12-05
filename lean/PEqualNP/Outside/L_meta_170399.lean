import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170399_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [9, 1]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [11]⟩, ⟨.or, [10, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170399_aux

theorem PEqualNP.Outside.L_meta_170399 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395405855522815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_170399_aux.C0, PEqualNP.Outside.L_meta_170399_aux.fan, by decide, by decide +kernel⟩
