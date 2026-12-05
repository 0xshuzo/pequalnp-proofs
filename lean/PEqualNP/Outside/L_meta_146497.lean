import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146497_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.or, [5, 0]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146497_aux

theorem PEqualNP.Outside.L_meta_146497 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727515178969770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146497_aux.C0, PEqualNP.Outside.L_meta_146497_aux.fan, by decide, by decide +kernel⟩
