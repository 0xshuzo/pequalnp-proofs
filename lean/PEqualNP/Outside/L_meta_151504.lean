import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151504_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [5]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151504_aux

theorem PEqualNP.Outside.L_meta_151504 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (150117696982152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_151504_aux.C0, PEqualNP.Outside.L_meta_151504_aux.fan, by decide, by decide +kernel⟩
