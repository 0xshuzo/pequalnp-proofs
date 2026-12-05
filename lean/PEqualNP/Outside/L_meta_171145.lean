import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171145_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [10, 0]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171145_aux

theorem PEqualNP.Outside.L_meta_171145 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1414877269 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171145_aux.C0, PEqualNP.Outside.L_meta_171145_aux.fan, by decide, by decide +kernel⟩
