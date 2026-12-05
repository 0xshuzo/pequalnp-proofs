import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158545_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158545_aux

theorem PEqualNP.Outside.L_meta_158545 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709547200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_158545_aux.C0, PEqualNP.Outside.L_meta_158545_aux.fan, by decide, by decide +kernel⟩

