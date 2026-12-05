import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155307_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 7]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155307_aux

theorem PEqualNP.Outside.L_meta_155307 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14052289683250201347 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_155307_aux.C0, PEqualNP.Outside.L_meta_155307_aux.fan, by decide, by decide +kernel⟩
