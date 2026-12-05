import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148639_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 5]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148639_aux

theorem PEqualNP.Outside.L_meta_148639 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4294954239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_148639_aux.C0, PEqualNP.Outside.L_meta_148639_aux.fan, by decide, by decide +kernel⟩
