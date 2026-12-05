import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141598_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [10, 5]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141598_aux

theorem PEqualNP.Outside.L_meta_141598 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446497920543883264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_141598_aux.C0, PEqualNP.Outside.L_meta_141598_aux.fan, by decide, by decide +kernel⟩
