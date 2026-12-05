import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151719_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [10, 1]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151719_aux

theorem PEqualNP.Outside.L_meta_151719 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_151719_aux.C0, PEqualNP.Outside.L_meta_151719_aux.fan, by decide, by decide +kernel⟩
