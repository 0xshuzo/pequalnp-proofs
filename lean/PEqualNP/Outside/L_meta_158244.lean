import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158244_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158244_aux

theorem PEqualNP.Outside.L_meta_158244 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727516358901760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158244_aux.C0, PEqualNP.Outside.L_meta_158244_aux.fan, by decide, by decide +kernel⟩
