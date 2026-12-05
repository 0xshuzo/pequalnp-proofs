import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146853_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [11, 5]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146853_aux

theorem PEqualNP.Outside.L_meta_146853 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069582883336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_146853_aux.C0, PEqualNP.Outside.L_meta_146853_aux.fan, by decide, by decide +kernel⟩
