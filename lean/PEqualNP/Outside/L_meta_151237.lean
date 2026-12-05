import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151237_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151237_aux

theorem PEqualNP.Outside.L_meta_151237 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388630329745600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_151237_aux.C0, PEqualNP.Outside.L_meta_151237_aux.fan, by decide, by decide +kernel⟩
