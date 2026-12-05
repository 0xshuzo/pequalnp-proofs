import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146958_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [1]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146958_aux

theorem PEqualNP.Outside.L_meta_146958 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472329400034275633 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146958_aux.C0, PEqualNP.Outside.L_meta_146958_aux.fan, by decide, by decide +kernel⟩
