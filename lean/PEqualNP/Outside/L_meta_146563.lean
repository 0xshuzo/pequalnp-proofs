import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146563_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 0]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146563_aux

theorem PEqualNP.Outside.L_meta_146563 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9847836000240962218 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146563_aux.C0, PEqualNP.Outside.L_meta_146563_aux.fan, by decide, by decide +kernel⟩
