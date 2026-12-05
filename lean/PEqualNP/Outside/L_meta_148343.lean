import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148343_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 5]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148343_aux

theorem PEqualNP.Outside.L_meta_148343 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069583055530 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_148343_aux.C0, PEqualNP.Outside.L_meta_148343_aux.fan, by decide, by decide +kernel⟩
