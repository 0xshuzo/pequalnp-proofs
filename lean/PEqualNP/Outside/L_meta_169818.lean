import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169818_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.not, [2]⟩, ⟨.not, [5]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169818_aux

theorem PEqualNP.Outside.L_meta_169818 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723342341202310645 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_169818_aux.C0, PEqualNP.Outside.L_meta_169818_aux.fan, by decide, by decide +kernel⟩
