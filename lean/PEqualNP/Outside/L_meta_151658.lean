import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151658_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151658_aux

theorem PEqualNP.Outside.L_meta_151658 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427322377621405713 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_151658_aux.C0, PEqualNP.Outside.L_meta_151658_aux.fan, by decide, by decide +kernel⟩
