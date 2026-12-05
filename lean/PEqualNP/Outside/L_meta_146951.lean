import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146951_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [3]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146951_aux

theorem PEqualNP.Outside.L_meta_146951 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776484150149375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146951_aux.C0, PEqualNP.Outside.L_meta_146951_aux.fan, by decide, by decide +kernel⟩
