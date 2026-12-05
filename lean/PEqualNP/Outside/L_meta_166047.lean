import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166047_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [11, 3]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166047_aux

theorem PEqualNP.Outside.L_meta_166047 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12682330064721805312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_166047_aux.C0, PEqualNP.Outside.L_meta_166047_aux.fan, by decide, by decide +kernel⟩
