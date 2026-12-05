import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158975_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158975_aux

theorem PEqualNP.Outside.L_meta_158975 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3530805611711164671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_158975_aux.C0, PEqualNP.Outside.L_meta_158975_aux.fan, by decide, by decide +kernel⟩

