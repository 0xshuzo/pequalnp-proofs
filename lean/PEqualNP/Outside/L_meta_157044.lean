import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157044_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [0]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [12, 2]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157044_aux

theorem PEqualNP.Outside.L_meta_157044 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17868031521339797744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_157044_aux.C0, PEqualNP.Outside.L_meta_157044_aux.fan, by decide, by decide +kernel⟩
