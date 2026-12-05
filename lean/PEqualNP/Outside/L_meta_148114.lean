import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148114_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 2]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148114_aux

theorem PEqualNP.Outside.L_meta_148114 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073574809599 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148114_aux.C0, PEqualNP.Outside.L_meta_148114_aux.fan, by decide, by decide +kernel⟩
