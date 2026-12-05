import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151715_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151715_aux

theorem PEqualNP.Outside.L_meta_151715 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6076556857425526784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_151715_aux.C0, PEqualNP.Outside.L_meta_151715_aux.fan, by decide, by decide +kernel⟩
