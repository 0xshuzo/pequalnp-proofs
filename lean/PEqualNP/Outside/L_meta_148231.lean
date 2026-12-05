import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148231_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [9, 7]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148231_aux

theorem PEqualNP.Outside.L_meta_148231 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709354992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148231_aux.C0, PEqualNP.Outside.L_meta_148231_aux.fan, by decide, by decide +kernel⟩
