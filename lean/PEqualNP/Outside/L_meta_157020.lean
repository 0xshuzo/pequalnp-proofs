import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157020_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [2]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157020_aux

theorem PEqualNP.Outside.L_meta_157020 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1083689698653637120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157020_aux.C0, PEqualNP.Outside.L_meta_157020_aux.fan, by decide, by decide +kernel⟩
