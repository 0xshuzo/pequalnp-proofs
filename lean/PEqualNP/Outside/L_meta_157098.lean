import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157098_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 7]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157098_aux

theorem PEqualNP.Outside.L_meta_157098 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14465782733441335296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_157098_aux.C0, PEqualNP.Outside.L_meta_157098_aux.fan, by decide, by decide +kernel⟩
