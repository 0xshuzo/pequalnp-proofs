import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154819_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154819_aux

theorem PEqualNP.Outside.L_meta_154819 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226278802444566528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_154819_aux.C0, PEqualNP.Outside.L_meta_154819_aux.fan, by decide, by decide +kernel⟩
