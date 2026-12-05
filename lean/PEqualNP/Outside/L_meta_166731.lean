import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166731_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [6, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166731_aux

theorem PEqualNP.Outside.L_meta_166731 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914691247002965 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_166731_aux.C0, PEqualNP.Outside.L_meta_166731_aux.fan, by decide, by decide +kernel⟩
