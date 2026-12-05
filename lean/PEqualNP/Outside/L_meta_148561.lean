import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148561_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [3]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 1]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148561_aux

theorem PEqualNP.Outside.L_meta_148561 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47851476402179310 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_148561_aux.C0, PEqualNP.Outside.L_meta_148561_aux.fan, by decide, by decide +kernel⟩
