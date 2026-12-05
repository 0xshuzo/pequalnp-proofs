import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159264_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [5, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159264_aux

theorem PEqualNP.Outside.L_meta_159264 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (176471616258048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_159264_aux.C0, PEqualNP.Outside.L_meta_159264_aux.fan, by decide, by decide +kernel⟩
