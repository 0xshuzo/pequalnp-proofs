import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147944_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147944_aux

theorem PEqualNP.Outside.L_meta_147944 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17872526359352834055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_147944_aux.C0, PEqualNP.Outside.L_meta_147944_aux.fan, by decide, by decide +kernel⟩
