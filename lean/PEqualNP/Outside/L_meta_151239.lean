import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151239_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 3]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151239_aux

theorem PEqualNP.Outside.L_meta_151239 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (855642368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_151239_aux.C0, PEqualNP.Outside.L_meta_151239_aux.fan, by decide, by decide +kernel⟩
