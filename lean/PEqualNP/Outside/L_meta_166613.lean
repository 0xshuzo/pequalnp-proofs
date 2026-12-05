import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166613_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166613_aux

theorem PEqualNP.Outside.L_meta_166613 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14762180406581709960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_166613_aux.C0, PEqualNP.Outside.L_meta_166613_aux.fan, by decide, by decide +kernel⟩
