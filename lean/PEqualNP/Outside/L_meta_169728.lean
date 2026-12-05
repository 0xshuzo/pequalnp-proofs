import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169728_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.not, [1]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 0]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169728_aux

theorem PEqualNP.Outside.L_meta_169728 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295577548298955424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_169728_aux.C0, PEqualNP.Outside.L_meta_169728_aux.fan, by decide, by decide +kernel⟩
