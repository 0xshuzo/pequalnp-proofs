import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146973_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 2]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146973_aux

theorem PEqualNP.Outside.L_meta_146973 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446741861801393660 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146973_aux.C0, PEqualNP.Outside.L_meta_146973_aux.fan, by decide, by decide +kernel⟩
