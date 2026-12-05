import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149830_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149830_aux

theorem PEqualNP.Outside.L_meta_149830 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3108366617086731 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_149830_aux.C0, PEqualNP.Outside.L_meta_149830_aux.fan, by decide, by decide +kernel⟩
