import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165179_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [10, 2]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165179_aux

theorem PEqualNP.Outside.L_meta_165179 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152921504606846976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165179_aux.C0, PEqualNP.Outside.L_meta_165179_aux.fan, by decide, by decide +kernel⟩

