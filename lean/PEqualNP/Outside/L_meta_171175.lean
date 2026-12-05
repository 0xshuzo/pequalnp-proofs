import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171175_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [10, 0]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171175_aux

theorem PEqualNP.Outside.L_meta_171175 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073422957290 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_171175_aux.C0, PEqualNP.Outside.L_meta_171175_aux.fan, by decide, by decide +kernel⟩
