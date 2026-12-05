import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158321_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 5]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158321_aux

theorem PEqualNP.Outside.L_meta_158321 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297827137636794368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_158321_aux.C0, PEqualNP.Outside.L_meta_158321_aux.fan, by decide, by decide +kernel⟩
