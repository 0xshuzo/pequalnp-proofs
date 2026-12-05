import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157790_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157790_aux

theorem PEqualNP.Outside.L_meta_157790 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (104861879197535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157790_aux.C0, PEqualNP.Outside.L_meta_157790_aux.fan, by decide, by decide +kernel⟩
