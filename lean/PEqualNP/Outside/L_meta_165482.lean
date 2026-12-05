import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165482_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165482_aux

theorem PEqualNP.Outside.L_meta_165482 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17348042240286523392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165482_aux.C0, PEqualNP.Outside.L_meta_165482_aux.fan, by decide, by decide +kernel⟩
