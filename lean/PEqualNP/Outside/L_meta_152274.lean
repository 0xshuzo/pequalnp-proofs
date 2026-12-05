import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152274_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152274_aux

theorem PEqualNP.Outside.L_meta_152274 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16056565 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_152274_aux.C0, PEqualNP.Outside.L_meta_152274_aux.fan, by decide, by decide +kernel⟩
