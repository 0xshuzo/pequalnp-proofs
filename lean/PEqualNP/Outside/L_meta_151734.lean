import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151734_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [3, 2]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151734_aux

theorem PEqualNP.Outside.L_meta_151734 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8104069712884234103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_151734_aux.C0, PEqualNP.Outside.L_meta_151734_aux.fan, by decide, by decide +kernel⟩
