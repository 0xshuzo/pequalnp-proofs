import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143023_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 1]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143023_aux

theorem PEqualNP.Outside.L_meta_143023 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229670778637176060 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_143023_aux.C0, PEqualNP.Outside.L_meta_143023_aux.fan, by decide, by decide +kernel⟩
