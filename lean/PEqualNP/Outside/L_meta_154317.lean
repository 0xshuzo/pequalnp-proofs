import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154317_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154317_aux

theorem PEqualNP.Outside.L_meta_154317 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974412462828276940 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_154317_aux.C0, PEqualNP.Outside.L_meta_154317_aux.fan, by decide, by decide +kernel⟩
