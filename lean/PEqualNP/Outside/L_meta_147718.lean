import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147718_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147718_aux

theorem PEqualNP.Outside.L_meta_147718 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (220411464116014863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_147718_aux.C0, PEqualNP.Outside.L_meta_147718_aux.fan, by decide, by decide +kernel⟩
