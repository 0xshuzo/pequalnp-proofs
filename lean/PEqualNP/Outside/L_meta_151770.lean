import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151770_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151770_aux

theorem PEqualNP.Outside.L_meta_151770 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17348147020561186764 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_151770_aux.C0, PEqualNP.Outside.L_meta_151770_aux.fan, by decide, by decide +kernel⟩
