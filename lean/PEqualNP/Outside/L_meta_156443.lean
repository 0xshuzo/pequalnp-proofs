import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156443_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156443_aux

theorem PEqualNP.Outside.L_meta_156443 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157517824257709140 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_156443_aux.C0, PEqualNP.Outside.L_meta_156443_aux.fan, by decide, by decide +kernel⟩
