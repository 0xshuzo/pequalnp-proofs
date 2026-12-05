import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158183_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [1]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [12, 6]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158183_aux

theorem PEqualNP.Outside.L_meta_158183 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641735342915584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_158183_aux.C0, PEqualNP.Outside.L_meta_158183_aux.fan, by decide, by decide +kernel⟩
