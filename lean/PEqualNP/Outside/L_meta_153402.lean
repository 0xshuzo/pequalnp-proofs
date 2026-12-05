import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153402_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153402_aux

theorem PEqualNP.Outside.L_meta_153402 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889382724730355711 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_153402_aux.C0, PEqualNP.Outside.L_meta_153402_aux.fan, by decide, by decide +kernel⟩
