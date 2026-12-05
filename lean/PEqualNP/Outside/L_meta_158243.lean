import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158243_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158243_aux

theorem PEqualNP.Outside.L_meta_158243 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15963252457690663048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_158243_aux.C0, PEqualNP.Outside.L_meta_158243_aux.fan, by decide, by decide +kernel⟩
