import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148206_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 1]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148206_aux

theorem PEqualNP.Outside.L_meta_148206 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757416231292948431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148206_aux.C0, PEqualNP.Outside.L_meta_148206_aux.fan, by decide, by decide +kernel⟩
