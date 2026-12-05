import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148191_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148191_aux

theorem PEqualNP.Outside.L_meta_148191 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229782938247312179 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148191_aux.C0, PEqualNP.Outside.L_meta_148191_aux.fan, by decide, by decide +kernel⟩
