import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171199_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.not, [4]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171199_aux

theorem PEqualNP.Outside.L_meta_171199 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070488273919 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171199_aux.C0, PEqualNP.Outside.L_meta_171199_aux.fan, by decide, by decide +kernel⟩
