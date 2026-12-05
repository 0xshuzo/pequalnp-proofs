import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158284_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158284_aux

theorem PEqualNP.Outside.L_meta_158284 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321811051061435869 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158284_aux.C0, PEqualNP.Outside.L_meta_158284_aux.fan, by decide, by decide +kernel⟩
