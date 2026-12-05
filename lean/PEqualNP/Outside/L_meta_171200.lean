import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171200_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171200_aux

theorem PEqualNP.Outside.L_meta_171200 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15986934255942893568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171200_aux.C0, PEqualNP.Outside.L_meta_171200_aux.fan, by decide, by decide +kernel⟩
