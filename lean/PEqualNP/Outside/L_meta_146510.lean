import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146510_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146510_aux

theorem PEqualNP.Outside.L_meta_146510 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085098177344768779 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146510_aux.C0, PEqualNP.Outside.L_meta_146510_aux.fan, by decide, by decide +kernel⟩
