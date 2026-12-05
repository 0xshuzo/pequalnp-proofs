import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151547_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 1]⟩, ⟨.not, [10]⟩, ⟨.or, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151547_aux

theorem PEqualNP.Outside.L_meta_151547 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757451549681451007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_151547_aux.C0, PEqualNP.Outside.L_meta_151547_aux.fan, by decide, by decide +kernel⟩
