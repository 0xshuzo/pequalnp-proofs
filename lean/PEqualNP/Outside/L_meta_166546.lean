import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166546_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166546_aux

theorem PEqualNP.Outside.L_meta_166546 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073624660640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_166546_aux.C0, PEqualNP.Outside.L_meta_166546_aux.fan, by decide, by decide +kernel⟩
