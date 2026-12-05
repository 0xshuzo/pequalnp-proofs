import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140351_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140351_aux

theorem PEqualNP.Outside.L_meta_140351 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1433884023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_140351_aux.C0, PEqualNP.Outside.L_meta_140351_aux.fan, by decide, by decide +kernel⟩
