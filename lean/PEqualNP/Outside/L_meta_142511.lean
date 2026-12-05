import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142511_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142511_aux

theorem PEqualNP.Outside.L_meta_142511 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214412031999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_142511_aux.C0, PEqualNP.Outside.L_meta_142511_aux.fan, by decide, by decide +kernel⟩
