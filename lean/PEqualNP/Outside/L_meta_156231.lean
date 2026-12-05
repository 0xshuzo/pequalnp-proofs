import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156231_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.not, [3]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [6, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156231_aux

theorem PEqualNP.Outside.L_meta_156231 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2694881535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_156231_aux.C0, PEqualNP.Outside.L_meta_156231_aux.fan, by decide, by decide +kernel⟩
