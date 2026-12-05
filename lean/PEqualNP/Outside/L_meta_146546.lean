import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146546_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [9, 2]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146546_aux

theorem PEqualNP.Outside.L_meta_146546 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217020518716343043 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146546_aux.C0, PEqualNP.Outside.L_meta_146546_aux.fan, by decide, by decide +kernel⟩
