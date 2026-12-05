import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150700_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150700_aux

theorem PEqualNP.Outside.L_meta_150700 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446639211830312960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_150700_aux.C0, PEqualNP.Outside.L_meta_150700_aux.fan, by decide, by decide +kernel⟩
