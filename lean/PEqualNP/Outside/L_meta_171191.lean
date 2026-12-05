import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171191_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [10, 8]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171191_aux

theorem PEqualNP.Outside.L_meta_171191 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229858727240226303 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171191_aux.C0, PEqualNP.Outside.L_meta_171191_aux.fan, by decide, by decide +kernel⟩
