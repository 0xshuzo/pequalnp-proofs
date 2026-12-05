import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149667_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 1]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149667_aux

theorem PEqualNP.Outside.L_meta_149667 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395259826630399 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_149667_aux.C0, PEqualNP.Outside.L_meta_149667_aux.fan, by decide, by decide +kernel⟩
