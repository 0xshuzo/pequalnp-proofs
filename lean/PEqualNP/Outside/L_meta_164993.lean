import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164993_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164993_aux

theorem PEqualNP.Outside.L_meta_164993 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17348130476094717900 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_164993_aux.C0, PEqualNP.Outside.L_meta_164993_aux.fan, by decide, by decide +kernel⟩

