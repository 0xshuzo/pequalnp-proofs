import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165529_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 5]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165529_aux

theorem PEqualNP.Outside.L_meta_165529 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574426968497586175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165529_aux.C0, PEqualNP.Outside.L_meta_165529_aux.fan, by decide, by decide +kernel⟩
