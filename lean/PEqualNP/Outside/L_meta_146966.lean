import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146966_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 1]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146966_aux

theorem PEqualNP.Outside.L_meta_146966 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446691297151418367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146966_aux.C0, PEqualNP.Outside.L_meta_146966_aux.fan, by decide, by decide +kernel⟩
