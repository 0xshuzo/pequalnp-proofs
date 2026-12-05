import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158023_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 0]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158023_aux

theorem PEqualNP.Outside.L_meta_158023 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12371295472465194927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_158023_aux.C0, PEqualNP.Outside.L_meta_158023_aux.fan, by decide, by decide +kernel⟩
