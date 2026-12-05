import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147793_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 1]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147793_aux

theorem PEqualNP.Outside.L_meta_147793 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15996748493024657407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_147793_aux.C0, PEqualNP.Outside.L_meta_147793_aux.fan, by decide, by decide +kernel⟩
