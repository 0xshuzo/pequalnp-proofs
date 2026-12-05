import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147986_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147986_aux

theorem PEqualNP.Outside.L_meta_147986 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687778512093376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_147986_aux.C0, PEqualNP.Outside.L_meta_147986_aux.fan, by decide, by decide +kernel⟩
