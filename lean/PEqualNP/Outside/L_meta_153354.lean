import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153354_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153354_aux

theorem PEqualNP.Outside.L_meta_153354 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17870001850590101504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_153354_aux.C0, PEqualNP.Outside.L_meta_153354_aux.fan, by decide, by decide +kernel⟩
