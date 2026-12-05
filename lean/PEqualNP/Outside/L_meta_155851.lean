import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155851_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [3, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155851_aux

theorem PEqualNP.Outside.L_meta_155851 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17831852606733383543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_155851_aux.C0, PEqualNP.Outside.L_meta_155851_aux.fan, by decide, by decide +kernel⟩
