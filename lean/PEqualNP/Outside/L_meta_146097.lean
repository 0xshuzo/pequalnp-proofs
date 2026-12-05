import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146097_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [10, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146097_aux

theorem PEqualNP.Outside.L_meta_146097 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8599060390188810205 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_146097_aux.C0, PEqualNP.Outside.L_meta_146097_aux.fan, by decide, by decide +kernel⟩
