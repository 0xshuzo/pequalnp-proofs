import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148426_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [10, 5]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148426_aux

theorem PEqualNP.Outside.L_meta_148426 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073706799061 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148426_aux.C0, PEqualNP.Outside.L_meta_148426_aux.fan, by decide, by decide +kernel⟩
