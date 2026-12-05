import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166723_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [11, 5]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166723_aux

theorem PEqualNP.Outside.L_meta_166723 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3675068137818030080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_166723_aux.C0, PEqualNP.Outside.L_meta_166723_aux.fan, by decide, by decide +kernel⟩
