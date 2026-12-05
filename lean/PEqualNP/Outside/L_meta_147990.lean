import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147990_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 2]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147990_aux

theorem PEqualNP.Outside.L_meta_147990 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481139388415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_147990_aux.C0, PEqualNP.Outside.L_meta_147990_aux.fan, by decide, by decide +kernel⟩
