import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165533_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.not, [3]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [12, 1]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165533_aux

theorem PEqualNP.Outside.L_meta_165533 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958926039448812 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_165533_aux.C0, PEqualNP.Outside.L_meta_165533_aux.fan, by decide, by decide +kernel⟩
