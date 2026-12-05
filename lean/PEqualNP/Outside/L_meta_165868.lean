import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165868_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165868_aux

theorem PEqualNP.Outside.L_meta_165868 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170959168176366 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_165868_aux.C0, PEqualNP.Outside.L_meta_165868_aux.fan, by decide, by decide +kernel⟩
