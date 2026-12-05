import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148152_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [1]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [10, 5]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148152_aux

theorem PEqualNP.Outside.L_meta_148152 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709516595 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148152_aux.C0, PEqualNP.Outside.L_meta_148152_aux.fan, by decide, by decide +kernel⟩
