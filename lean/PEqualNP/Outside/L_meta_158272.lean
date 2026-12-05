import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158272_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [4]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158272_aux

theorem PEqualNP.Outside.L_meta_158272 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4503595332446880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158272_aux.C0, PEqualNP.Outside.L_meta_158272_aux.fan, by decide, by decide +kernel⟩
