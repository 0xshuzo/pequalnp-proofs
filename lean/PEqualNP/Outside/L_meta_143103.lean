import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143103_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143103_aux

theorem PEqualNP.Outside.L_meta_143103 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6147413492792033280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_143103_aux.C0, PEqualNP.Outside.L_meta_143103_aux.fan, by decide, by decide +kernel⟩
