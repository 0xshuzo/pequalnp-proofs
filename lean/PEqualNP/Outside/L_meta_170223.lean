import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170223_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [11, 7]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170223_aux

theorem PEqualNP.Outside.L_meta_170223 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17510262535259988480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_170223_aux.C0, PEqualNP.Outside.L_meta_170223_aux.fan, by decide, by decide +kernel⟩
