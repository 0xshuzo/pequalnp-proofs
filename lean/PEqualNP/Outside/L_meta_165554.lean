import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165554_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165554_aux

theorem PEqualNP.Outside.L_meta_165554 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723165736189317200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165554_aux.C0, PEqualNP.Outside.L_meta_165554_aux.fan, by decide, by decide +kernel⟩
