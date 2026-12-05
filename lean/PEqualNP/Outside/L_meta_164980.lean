import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164980_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [3]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [10, 0]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164980_aux

theorem PEqualNP.Outside.L_meta_164980 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374685378733910783 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_164980_aux.C0, PEqualNP.Outside.L_meta_164980_aux.fan, by decide, by decide +kernel⟩

