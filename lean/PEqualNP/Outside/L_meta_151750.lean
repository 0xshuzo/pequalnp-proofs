import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151750_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 2]⟩, ⟨.not, [9]⟩, ⟨.not, [1]⟩, ⟨.or, [11, 0]⟩, ⟨.and, [10, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151750_aux

theorem PEqualNP.Outside.L_meta_151750 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1953184666628070171 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_151750_aux.C0, PEqualNP.Outside.L_meta_151750_aux.fan, by decide, by decide +kernel⟩
