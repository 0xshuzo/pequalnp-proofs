import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158269_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [4]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158269_aux

theorem PEqualNP.Outside.L_meta_158269 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470681807594 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158269_aux.C0, PEqualNP.Outside.L_meta_158269_aux.fan, by decide, by decide +kernel⟩
