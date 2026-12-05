import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145371_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145371_aux

theorem PEqualNP.Outside.L_meta_145371 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958926089890474 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_145371_aux.C0, PEqualNP.Outside.L_meta_145371_aux.fan, by decide, by decide +kernel⟩
