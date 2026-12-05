import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170243_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170243_aux

theorem PEqualNP.Outside.L_meta_170243 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4610630471158349820 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_170243_aux.C0, PEqualNP.Outside.L_meta_170243_aux.fan, by decide, by decide +kernel⟩
