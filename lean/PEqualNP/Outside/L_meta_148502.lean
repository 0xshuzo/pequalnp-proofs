import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148502_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [5]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148502_aux

theorem PEqualNP.Outside.L_meta_148502 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373273585755095039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_148502_aux.C0, PEqualNP.Outside.L_meta_148502_aux.fan, by decide, by decide +kernel⟩
