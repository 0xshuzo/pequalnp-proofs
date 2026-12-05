import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148276_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148276_aux

theorem PEqualNP.Outside.L_meta_148276 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413810997489478282 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148276_aux.C0, PEqualNP.Outside.L_meta_148276_aux.fan, by decide, by decide +kernel⟩
