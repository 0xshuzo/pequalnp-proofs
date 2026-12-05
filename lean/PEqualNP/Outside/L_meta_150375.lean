import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150375_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [11, 3]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150375_aux

theorem PEqualNP.Outside.L_meta_150375 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18431262713763659712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_150375_aux.C0, PEqualNP.Outside.L_meta_150375_aux.fan, by decide, by decide +kernel⟩
