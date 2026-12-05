import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156198_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [0]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [10, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156198_aux

theorem PEqualNP.Outside.L_meta_156198 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148909236628050015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_156198_aux.C0, PEqualNP.Outside.L_meta_156198_aux.fan, by decide, by decide +kernel⟩
