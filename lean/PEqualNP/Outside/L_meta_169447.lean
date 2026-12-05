import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169447_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [1]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169447_aux

theorem PEqualNP.Outside.L_meta_169447 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472328296227676192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_169447_aux.C0, PEqualNP.Outside.L_meta_169447_aux.fan, by decide, by decide +kernel⟩
