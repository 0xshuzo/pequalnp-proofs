import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158204_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 6]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [11, 3]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158204_aux

theorem PEqualNP.Outside.L_meta_158204 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15925008662125412096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158204_aux.C0, PEqualNP.Outside.L_meta_158204_aux.fan, by decide, by decide +kernel⟩
