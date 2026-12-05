import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171251_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171251_aux

theorem PEqualNP.Outside.L_meta_171251 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17197820544947383424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171251_aux.C0, PEqualNP.Outside.L_meta_171251_aux.fan, by decide, by decide +kernel⟩
