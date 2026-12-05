import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158719_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [8]⟩, ⟨.not, [0]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158719_aux

theorem PEqualNP.Outside.L_meta_158719 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5788626719620814165 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158719_aux.C0, PEqualNP.Outside.L_meta_158719_aux.fan, by decide, by decide +kernel⟩
