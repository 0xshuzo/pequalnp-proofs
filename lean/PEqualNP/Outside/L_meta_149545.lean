import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149545_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149545_aux

theorem PEqualNP.Outside.L_meta_149545 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (211930866319359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_149545_aux.C0, PEqualNP.Outside.L_meta_149545_aux.fan, by decide, by decide +kernel⟩
