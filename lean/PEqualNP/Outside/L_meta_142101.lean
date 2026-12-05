import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142101_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 4]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142101_aux

theorem PEqualNP.Outside.L_meta_142101 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14973342864586309632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_142101_aux.C0, PEqualNP.Outside.L_meta_142101_aux.fan, by decide, by decide +kernel⟩
