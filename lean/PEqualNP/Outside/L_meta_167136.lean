import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167136_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [4, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167136_aux

theorem PEqualNP.Outside.L_meta_167136 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1081089087366024396 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_167136_aux.C0, PEqualNP.Outside.L_meta_167136_aux.fan, by decide, by decide +kernel⟩
