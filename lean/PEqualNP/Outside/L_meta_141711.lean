import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141711_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [7, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141711_aux

theorem PEqualNP.Outside.L_meta_141711 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207390840222908416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_141711_aux.C0, PEqualNP.Outside.L_meta_141711_aux.fan, by decide, by decide +kernel⟩
