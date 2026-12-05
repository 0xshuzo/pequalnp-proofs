import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148623_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [10, 4]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148623_aux

theorem PEqualNP.Outside.L_meta_148623 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446478047730142732 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148623_aux.C0, PEqualNP.Outside.L_meta_148623_aux.fan, by decide, by decide +kernel⟩
