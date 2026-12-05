import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168252_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [11, 5]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168252_aux

theorem PEqualNP.Outside.L_meta_168252 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428994382624456704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_168252_aux.C0, PEqualNP.Outside.L_meta_168252_aux.fan, by decide, by decide +kernel⟩
