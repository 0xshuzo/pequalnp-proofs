import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158102_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158102_aux

theorem PEqualNP.Outside.L_meta_158102 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085155575303454719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_158102_aux.C0, PEqualNP.Outside.L_meta_158102_aux.fan, by decide, by decide +kernel⟩
