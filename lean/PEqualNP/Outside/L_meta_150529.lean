import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150529_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150529_aux

theorem PEqualNP.Outside.L_meta_150529 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (360293468672767778 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_150529_aux.C0, PEqualNP.Outside.L_meta_150529_aux.fan, by decide, by decide +kernel⟩
