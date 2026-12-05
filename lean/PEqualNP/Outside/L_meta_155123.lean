import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155123_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.not, [2]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [0, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155123_aux

theorem PEqualNP.Outside.L_meta_155123 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297791853048793738 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_155123_aux.C0, PEqualNP.Outside.L_meta_155123_aux.fan, by decide, by decide +kernel⟩
