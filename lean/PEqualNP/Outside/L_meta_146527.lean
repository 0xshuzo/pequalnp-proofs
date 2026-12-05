import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146527_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [3, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146527_aux

theorem PEqualNP.Outside.L_meta_146527 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17524632046569521151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146527_aux.C0, PEqualNP.Outside.L_meta_146527_aux.fan, by decide, by decide +kernel⟩
