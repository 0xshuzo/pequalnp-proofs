import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171142_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [2]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [11, 6]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171142_aux

theorem PEqualNP.Outside.L_meta_171142 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17289300204493668352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171142_aux.C0, PEqualNP.Outside.L_meta_171142_aux.fan, by decide, by decide +kernel⟩
