import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152374_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152374_aux

theorem PEqualNP.Outside.L_meta_152374 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226345803046242304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_152374_aux.C0, PEqualNP.Outside.L_meta_152374_aux.fan, by decide, by decide +kernel⟩
