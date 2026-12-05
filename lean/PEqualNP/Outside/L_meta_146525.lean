import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146525_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146525_aux

theorem PEqualNP.Outside.L_meta_146525 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365863670214533375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146525_aux.C0, PEqualNP.Outside.L_meta_146525_aux.fan, by decide, by decide +kernel⟩
