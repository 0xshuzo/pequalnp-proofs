import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170382_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [4]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170382_aux

theorem PEqualNP.Outside.L_meta_170382 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297923124429258732 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_170382_aux.C0, PEqualNP.Outside.L_meta_170382_aux.fan, by decide, by decide +kernel⟩
