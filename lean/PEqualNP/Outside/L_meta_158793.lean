import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158793_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.not, [1]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158793_aux

theorem PEqualNP.Outside.L_meta_158793 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2305878194122653696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_158793_aux.C0, PEqualNP.Outside.L_meta_158793_aux.fan, by decide, by decide +kernel⟩
