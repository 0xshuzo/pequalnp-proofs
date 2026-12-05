import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165661_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.not, [2]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165661_aux

theorem PEqualNP.Outside.L_meta_165661 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12587011257156897804 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165661_aux.C0, PEqualNP.Outside.L_meta_165661_aux.fan, by decide, by decide +kernel⟩

