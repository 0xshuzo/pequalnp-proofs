import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152613_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152613_aux

theorem PEqualNP.Outside.L_meta_152613 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2536409717680579379 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_152613_aux.C0, PEqualNP.Outside.L_meta_152613_aux.fan, by decide, by decide +kernel⟩
