import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165154_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [10, 1]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165154_aux

theorem PEqualNP.Outside.L_meta_165154 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14449799407849701376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165154_aux.C0, PEqualNP.Outside.L_meta_165154_aux.fan, by decide, by decide +kernel⟩

