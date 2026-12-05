import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146860_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146860_aux

theorem PEqualNP.Outside.L_meta_146860 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3526318508231098368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146860_aux.C0, PEqualNP.Outside.L_meta_146860_aux.fan, by decide, by decide +kernel⟩
