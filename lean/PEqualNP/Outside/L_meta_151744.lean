import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151744_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151744_aux

theorem PEqualNP.Outside.L_meta_151744 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771750702429565168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_151744_aux.C0, PEqualNP.Outside.L_meta_151744_aux.fan, by decide, by decide +kernel⟩
