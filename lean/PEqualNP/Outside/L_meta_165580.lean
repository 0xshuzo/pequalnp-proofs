import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165580_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165580_aux

theorem PEqualNP.Outside.L_meta_165580 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14356319031132398 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165580_aux.C0, PEqualNP.Outside.L_meta_165580_aux.fan, by decide, by decide +kernel⟩
