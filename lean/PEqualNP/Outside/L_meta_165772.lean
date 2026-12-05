import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165772_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [8, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165772_aux

theorem PEqualNP.Outside.L_meta_165772 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17868021995354980181 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165772_aux.C0, PEqualNP.Outside.L_meta_165772_aux.fan, by decide, by decide +kernel⟩
