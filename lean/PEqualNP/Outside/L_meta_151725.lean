import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151725_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [5, 0]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151725_aux

theorem PEqualNP.Outside.L_meta_151725 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15372427468442959871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_151725_aux.C0, PEqualNP.Outside.L_meta_151725_aux.fan, by decide, by decide +kernel⟩
