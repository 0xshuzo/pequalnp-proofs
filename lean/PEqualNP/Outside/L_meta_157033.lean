import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157033_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157033_aux

theorem PEqualNP.Outside.L_meta_157033 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777215754229759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157033_aux.C0, PEqualNP.Outside.L_meta_157033_aux.fan, by decide, by decide +kernel⟩
