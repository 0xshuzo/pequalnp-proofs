import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171202_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [1]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [8, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171202_aux

theorem PEqualNP.Outside.L_meta_171202 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17519832831858242338 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171202_aux.C0, PEqualNP.Outside.L_meta_171202_aux.fan, by decide, by decide +kernel⟩
