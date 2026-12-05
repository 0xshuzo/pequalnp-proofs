import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152560_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152560_aux

theorem PEqualNP.Outside.L_meta_152560 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958921809428684 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_152560_aux.C0, PEqualNP.Outside.L_meta_152560_aux.fan, by decide, by decide +kernel⟩
