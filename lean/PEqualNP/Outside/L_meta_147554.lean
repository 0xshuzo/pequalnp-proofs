import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147554_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 5]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147554_aux

theorem PEqualNP.Outside.L_meta_147554 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073540793840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_147554_aux.C0, PEqualNP.Outside.L_meta_147554_aux.fan, by decide, by decide +kernel⟩
