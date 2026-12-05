import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149560_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.not, [2]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 6]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149560_aux

theorem PEqualNP.Outside.L_meta_149560 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085048725688877055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_149560_aux.C0, PEqualNP.Outside.L_meta_149560_aux.fan, by decide, by decide +kernel⟩
