import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157897_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [6]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [11, 0]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157897_aux

theorem PEqualNP.Outside.L_meta_157897 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382477228778 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157897_aux.C0, PEqualNP.Outside.L_meta_157897_aux.fan, by decide, by decide +kernel⟩
