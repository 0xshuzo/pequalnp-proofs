import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151290_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.not, [3]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 1]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151290_aux

theorem PEqualNP.Outside.L_meta_151290 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57421719895277760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_151290_aux.C0, PEqualNP.Outside.L_meta_151290_aux.fan, by decide, by decide +kernel⟩
