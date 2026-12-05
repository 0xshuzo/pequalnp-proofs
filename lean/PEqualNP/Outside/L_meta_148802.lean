import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148802_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148802_aux

theorem PEqualNP.Outside.L_meta_148802 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11745285572040565503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_148802_aux.C0, PEqualNP.Outside.L_meta_148802_aux.fan, by decide, by decide +kernel⟩
