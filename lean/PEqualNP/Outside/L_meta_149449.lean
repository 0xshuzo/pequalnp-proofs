import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149449_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 2]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149449_aux

theorem PEqualNP.Outside.L_meta_149449 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (808480880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_149449_aux.C0, PEqualNP.Outside.L_meta_149449_aux.fan, by decide, by decide +kernel⟩
