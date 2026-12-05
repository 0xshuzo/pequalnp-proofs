import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170432_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [11, 6]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170432_aux

theorem PEqualNP.Outside.L_meta_170432 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16933511507742796543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_170432_aux.C0, PEqualNP.Outside.L_meta_170432_aux.fan, by decide, by decide +kernel⟩
