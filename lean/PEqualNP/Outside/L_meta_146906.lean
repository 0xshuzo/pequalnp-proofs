import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146906_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [9, 1]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146906_aux

theorem PEqualNP.Outside.L_meta_146906 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229764174107849523 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146906_aux.C0, PEqualNP.Outside.L_meta_146906_aux.fan, by decide, by decide +kernel⟩
