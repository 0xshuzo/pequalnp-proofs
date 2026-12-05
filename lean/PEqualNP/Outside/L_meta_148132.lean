import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148132_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.not, [2]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148132_aux

theorem PEqualNP.Outside.L_meta_148132 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9155676272000466703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148132_aux.C0, PEqualNP.Outside.L_meta_148132_aux.fan, by decide, by decide +kernel⟩
