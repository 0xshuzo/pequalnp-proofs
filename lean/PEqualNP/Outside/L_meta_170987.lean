import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170987_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170987_aux

theorem PEqualNP.Outside.L_meta_170987 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723554921376936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_170987_aux.C0, PEqualNP.Outside.L_meta_170987_aux.fan, by decide, by decide +kernel⟩
