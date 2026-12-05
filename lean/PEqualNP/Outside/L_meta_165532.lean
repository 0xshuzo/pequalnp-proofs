import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165532_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 4]⟩, ⟨.or, [12, 9]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165532_aux

theorem PEqualNP.Outside.L_meta_165532 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727516609638400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_165532_aux.C0, PEqualNP.Outside.L_meta_165532_aux.fan, by decide, by decide +kernel⟩
