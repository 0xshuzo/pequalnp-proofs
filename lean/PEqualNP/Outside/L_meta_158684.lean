import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158684_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [5, 0]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158684_aux

theorem PEqualNP.Outside.L_meta_158684 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6124988955999403904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158684_aux.C0, PEqualNP.Outside.L_meta_158684_aux.fan, by decide, by decide +kernel⟩
