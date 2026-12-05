import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164677_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [10, 2]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164677_aux

theorem PEqualNP.Outside.L_meta_164677 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17339035178472890592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_164677_aux.C0, PEqualNP.Outside.L_meta_164677_aux.fan, by decide, by decide +kernel⟩
