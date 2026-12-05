import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151070_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [11, 2]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151070_aux

theorem PEqualNP.Outside.L_meta_151070 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11538222245862178816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_151070_aux.C0, PEqualNP.Outside.L_meta_151070_aux.fan, by decide, by decide +kernel⟩
