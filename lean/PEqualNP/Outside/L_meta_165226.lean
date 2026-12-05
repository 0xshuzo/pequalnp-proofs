import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165226_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.not, [4]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165226_aux

theorem PEqualNP.Outside.L_meta_165226 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281472837681151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165226_aux.C0, PEqualNP.Outside.L_meta_165226_aux.fan, by decide, by decide +kernel⟩

