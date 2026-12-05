import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170986_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [0]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [11, 7]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170986_aux

theorem PEqualNP.Outside.L_meta_170986 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974257933138739264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_170986_aux.C0, PEqualNP.Outside.L_meta_170986_aux.fan, by decide, by decide +kernel⟩
