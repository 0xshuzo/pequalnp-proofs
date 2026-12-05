import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165469_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 0]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 1]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165469_aux

theorem PEqualNP.Outside.L_meta_165469 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5497853135702215884 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_165469_aux.C0, PEqualNP.Outside.L_meta_165469_aux.fan, by decide, by decide +kernel⟩
