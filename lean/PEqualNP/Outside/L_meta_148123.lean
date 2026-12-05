import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148123_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [10, 6]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148123_aux

theorem PEqualNP.Outside.L_meta_148123 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18203827462194920608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148123_aux.C0, PEqualNP.Outside.L_meta_148123_aux.fan, by decide, by decide +kernel⟩
