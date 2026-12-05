import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159045_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159045_aux

theorem PEqualNP.Outside.L_meta_159045 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14468034565324685376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_159045_aux.C0, PEqualNP.Outside.L_meta_159045_aux.fan, by decide, by decide +kernel⟩
