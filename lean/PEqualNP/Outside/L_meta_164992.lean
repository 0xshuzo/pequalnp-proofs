import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164992_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [0]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164992_aux

theorem PEqualNP.Outside.L_meta_164992 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (578721385719511995 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164992_aux.C0, PEqualNP.Outside.L_meta_164992_aux.fan, by decide, by decide +kernel⟩

