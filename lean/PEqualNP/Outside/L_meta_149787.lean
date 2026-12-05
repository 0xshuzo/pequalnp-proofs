import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149787_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 5]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 0]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149787_aux

theorem PEqualNP.Outside.L_meta_149787 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829383550970538 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_149787_aux.C0, PEqualNP.Outside.L_meta_149787_aux.fan, by decide, by decide +kernel⟩
