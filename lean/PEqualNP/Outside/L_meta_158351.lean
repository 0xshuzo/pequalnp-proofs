import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158351_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158351_aux

theorem PEqualNP.Outside.L_meta_158351 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14411298908615424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_158351_aux.C0, PEqualNP.Outside.L_meta_158351_aux.fan, by decide, by decide +kernel⟩
