import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167718_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [10, 2]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167718_aux

theorem PEqualNP.Outside.L_meta_167718 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481139319038 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_167718_aux.C0, PEqualNP.Outside.L_meta_167718_aux.fan, by decide, by decide +kernel⟩
