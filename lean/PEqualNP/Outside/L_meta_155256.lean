import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155256_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [1, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155256_aux

theorem PEqualNP.Outside.L_meta_155256 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757381738410590336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_155256_aux.C0, PEqualNP.Outside.L_meta_155256_aux.fan, by decide, by decide +kernel⟩
