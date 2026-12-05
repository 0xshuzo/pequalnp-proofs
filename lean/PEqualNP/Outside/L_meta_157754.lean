import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157754_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [11, 4]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157754_aux

theorem PEqualNP.Outside.L_meta_157754 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12252605739078123520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157754_aux.C0, PEqualNP.Outside.L_meta_157754_aux.fan, by decide, by decide +kernel⟩
