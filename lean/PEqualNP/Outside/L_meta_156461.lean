import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156461_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156461_aux

theorem PEqualNP.Outside.L_meta_156461 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14704195673184534528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_156461_aux.C0, PEqualNP.Outside.L_meta_156461_aux.fan, by decide, by decide +kernel⟩
