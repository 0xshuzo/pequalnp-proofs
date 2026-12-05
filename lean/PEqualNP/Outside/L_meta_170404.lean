import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170404_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170404_aux

theorem PEqualNP.Outside.L_meta_170404 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072109487605 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_170404_aux.C0, PEqualNP.Outside.L_meta_170404_aux.fan, by decide, by decide +kernel⟩
