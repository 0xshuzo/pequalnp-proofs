import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170973_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170973_aux

theorem PEqualNP.Outside.L_meta_170973 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361606159579995613 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_170973_aux.C0, PEqualNP.Outside.L_meta_170973_aux.fan, by decide, by decide +kernel⟩
