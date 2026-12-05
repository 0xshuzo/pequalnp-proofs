import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166172_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [2]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [11, 1]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166172_aux

theorem PEqualNP.Outside.L_meta_166172 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446691086698008526 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_166172_aux.C0, PEqualNP.Outside.L_meta_166172_aux.fan, by decide, by decide +kernel⟩
