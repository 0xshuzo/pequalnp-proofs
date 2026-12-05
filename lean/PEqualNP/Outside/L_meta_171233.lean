import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171233_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [1, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171233_aux

theorem PEqualNP.Outside.L_meta_171233 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348814741962547 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171233_aux.C0, PEqualNP.Outside.L_meta_171233_aux.fan, by decide, by decide +kernel⟩
