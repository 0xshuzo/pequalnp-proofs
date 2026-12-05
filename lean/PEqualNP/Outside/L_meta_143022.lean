import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143022_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 1]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143022_aux

theorem PEqualNP.Outside.L_meta_143022 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207353456257191116 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_143022_aux.C0, PEqualNP.Outside.L_meta_143022_aux.fan, by decide, by decide +kernel⟩
