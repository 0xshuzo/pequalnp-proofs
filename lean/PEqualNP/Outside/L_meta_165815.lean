import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165815_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [10, 0]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165815_aux

theorem PEqualNP.Outside.L_meta_165815 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12302614457077115562 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165815_aux.C0, PEqualNP.Outside.L_meta_165815_aux.fan, by decide, by decide +kernel⟩
