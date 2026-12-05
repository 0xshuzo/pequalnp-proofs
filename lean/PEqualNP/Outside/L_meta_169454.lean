import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169454_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [1, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 1]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169454_aux

theorem PEqualNP.Outside.L_meta_169454 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1125951446712332 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_169454_aux.C0, PEqualNP.Outside.L_meta_169454_aux.fan, by decide, by decide +kernel⟩
