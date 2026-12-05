import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165003_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [10, 4]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165003_aux

theorem PEqualNP.Outside.L_meta_165003 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641735705526272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165003_aux.C0, PEqualNP.Outside.L_meta_165003_aux.fan, by decide, by decide +kernel⟩

