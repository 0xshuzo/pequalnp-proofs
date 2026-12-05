import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146018_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 2]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146018_aux

theorem PEqualNP.Outside.L_meta_146018 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17339123139396825216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_146018_aux.C0, PEqualNP.Outside.L_meta_146018_aux.fan, by decide, by decide +kernel⟩
