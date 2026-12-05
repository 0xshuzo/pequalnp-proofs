import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164486_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164486_aux

theorem PEqualNP.Outside.L_meta_164486 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (26740668254584959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_164486_aux.C0, PEqualNP.Outside.L_meta_164486_aux.fan, by decide, by decide +kernel⟩
