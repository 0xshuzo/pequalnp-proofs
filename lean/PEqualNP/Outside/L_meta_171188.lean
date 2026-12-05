import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171188_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171188_aux

theorem PEqualNP.Outside.L_meta_171188 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4991471925810447428 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171188_aux.C0, PEqualNP.Outside.L_meta_171188_aux.fan, by decide, by decide +kernel⟩
