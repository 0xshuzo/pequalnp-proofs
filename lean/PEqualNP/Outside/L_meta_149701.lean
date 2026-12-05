import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149701_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.not, [4]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 1]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149701_aux

theorem PEqualNP.Outside.L_meta_149701 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829772961229959151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_149701_aux.C0, PEqualNP.Outside.L_meta_149701_aux.fan, by decide, by decide +kernel⟩
