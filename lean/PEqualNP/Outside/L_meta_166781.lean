import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166781_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [1]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [10, 5]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166781_aux

theorem PEqualNP.Outside.L_meta_166781 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3473172720349347840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_166781_aux.C0, PEqualNP.Outside.L_meta_166781_aux.fan, by decide, by decide +kernel⟩
