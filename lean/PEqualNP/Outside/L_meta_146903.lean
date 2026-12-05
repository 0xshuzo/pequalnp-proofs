import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146903_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [5, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146903_aux

theorem PEqualNP.Outside.L_meta_146903 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297917688432295935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_146903_aux.C0, PEqualNP.Outside.L_meta_146903_aux.fan, by decide, by decide +kernel⟩
