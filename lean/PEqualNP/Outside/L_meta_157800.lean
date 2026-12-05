import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157800_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [0]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [11, 1]⟩, ⟨.and, [9, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157800_aux

theorem PEqualNP.Outside.L_meta_157800 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757245124081632320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_157800_aux.C0, PEqualNP.Outside.L_meta_157800_aux.fan, by decide, by decide +kernel⟩
