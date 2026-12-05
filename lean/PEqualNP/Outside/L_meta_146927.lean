import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146927_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.not, [6]⟩, ⟨.not, [3]⟩, ⟨.not, [2]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [8, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146927_aux

theorem PEqualNP.Outside.L_meta_146927 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746770585573593087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_146927_aux.C0, PEqualNP.Outside.L_meta_146927_aux.fan, by decide, by decide +kernel⟩
