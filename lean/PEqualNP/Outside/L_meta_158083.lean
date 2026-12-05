import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158083_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 0]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158083_aux

theorem PEqualNP.Outside.L_meta_158083 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12303834180545937407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_158083_aux.C0, PEqualNP.Outside.L_meta_158083_aux.fan, by decide, by decide +kernel⟩
