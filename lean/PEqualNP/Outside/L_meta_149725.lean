import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149725_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [9, 5]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149725_aux

theorem PEqualNP.Outside.L_meta_149725 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1249185946641891327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_149725_aux.C0, PEqualNP.Outside.L_meta_149725_aux.fan, by decide, by decide +kernel⟩
