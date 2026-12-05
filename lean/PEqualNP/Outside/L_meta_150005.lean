import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150005_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [5, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150005_aux

theorem PEqualNP.Outside.L_meta_150005 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5764695487185731584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_150005_aux.C0, PEqualNP.Outside.L_meta_150005_aux.fan, by decide, by decide +kernel⟩
