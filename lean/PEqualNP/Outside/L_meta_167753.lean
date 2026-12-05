import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167753_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167753_aux

theorem PEqualNP.Outside.L_meta_167753 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17348077699523985408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_167753_aux.C0, PEqualNP.Outside.L_meta_167753_aux.fan, by decide, by decide +kernel⟩
