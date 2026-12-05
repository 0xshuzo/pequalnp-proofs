import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156740_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [3]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156740_aux

theorem PEqualNP.Outside.L_meta_156740 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1030792151232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_156740_aux.C0, PEqualNP.Outside.L_meta_156740_aux.fan, by decide, by decide +kernel⟩
