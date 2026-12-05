import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151270_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [10, 4]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151270_aux

theorem PEqualNP.Outside.L_meta_151270 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1166432304297410560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_151270_aux.C0, PEqualNP.Outside.L_meta_151270_aux.fan, by decide, by decide +kernel⟩
