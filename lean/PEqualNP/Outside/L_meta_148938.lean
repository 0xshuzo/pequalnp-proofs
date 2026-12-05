import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148938_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [2, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148938_aux

theorem PEqualNP.Outside.L_meta_148938 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17938102233694466288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_148938_aux.C0, PEqualNP.Outside.L_meta_148938_aux.fan, by decide, by decide +kernel⟩
