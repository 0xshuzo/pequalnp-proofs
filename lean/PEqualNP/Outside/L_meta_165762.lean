import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165762_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.not, [3]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [6]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165762_aux

theorem PEqualNP.Outside.L_meta_165762 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47851476196393215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165762_aux.C0, PEqualNP.Outside.L_meta_165762_aux.fan, by decide, by decide +kernel⟩
