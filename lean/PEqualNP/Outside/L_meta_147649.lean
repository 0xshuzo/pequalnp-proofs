import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147649_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.not, [1]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147649_aux

theorem PEqualNP.Outside.L_meta_147649 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11718545041224934048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_147649_aux.C0, PEqualNP.Outside.L_meta_147649_aux.fan, by decide, by decide +kernel⟩
