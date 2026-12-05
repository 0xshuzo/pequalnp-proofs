import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146524_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 0]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146524_aux

theorem PEqualNP.Outside.L_meta_146524 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1230908856479339861 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146524_aux.C0, PEqualNP.Outside.L_meta_146524_aux.fan, by decide, by decide +kernel⟩
