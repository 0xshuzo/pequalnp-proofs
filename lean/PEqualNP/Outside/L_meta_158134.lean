import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158134_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [2]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 0]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158134_aux

theorem PEqualNP.Outside.L_meta_158134 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12252792836433029674 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158134_aux.C0, PEqualNP.Outside.L_meta_158134_aux.fan, by decide, by decide +kernel⟩
