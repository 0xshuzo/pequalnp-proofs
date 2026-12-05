import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149694_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 5]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149694_aux

theorem PEqualNP.Outside.L_meta_149694 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069431296252 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_149694_aux.C0, PEqualNP.Outside.L_meta_149694_aux.fan, by decide, by decide +kernel⟩
