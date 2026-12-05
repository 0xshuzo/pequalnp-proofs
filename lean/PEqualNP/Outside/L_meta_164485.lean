import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164485_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [2]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [11, 10]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164485_aux

theorem PEqualNP.Outside.L_meta_164485 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3530822104385585151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_164485_aux.C0, PEqualNP.Outside.L_meta_164485_aux.fan, by decide, by decide +kernel⟩
