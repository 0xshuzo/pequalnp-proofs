import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165537_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165537_aux

theorem PEqualNP.Outside.L_meta_165537 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17627366022562511872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165537_aux.C0, PEqualNP.Outside.L_meta_165537_aux.fan, by decide, by decide +kernel⟩
