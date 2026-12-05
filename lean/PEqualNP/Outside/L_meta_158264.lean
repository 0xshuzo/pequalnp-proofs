import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158264_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158264_aux

theorem PEqualNP.Outside.L_meta_158264 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18068706416641765568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_158264_aux.C0, PEqualNP.Outside.L_meta_158264_aux.fan, by decide, by decide +kernel⟩
