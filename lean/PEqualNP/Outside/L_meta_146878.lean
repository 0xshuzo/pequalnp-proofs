import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146878_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146878_aux

theorem PEqualNP.Outside.L_meta_146878 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17433434157551190016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146878_aux.C0, PEqualNP.Outside.L_meta_146878_aux.fan, by decide, by decide +kernel⟩
