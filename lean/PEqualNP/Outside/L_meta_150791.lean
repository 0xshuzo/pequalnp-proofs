import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150791_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [9, 4]⟩, ⟨.not, [10]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [11, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150791_aux

theorem PEqualNP.Outside.L_meta_150791 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9851551169314798 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_150791_aux.C0, PEqualNP.Outside.L_meta_150791_aux.fan, by decide, by decide +kernel⟩
