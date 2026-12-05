import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166863_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166863_aux

theorem PEqualNP.Outside.L_meta_166863 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446481655502737749 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_166863_aux.C0, PEqualNP.Outside.L_meta_166863_aux.fan, by decide, by decide +kernel⟩
