import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150342_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.not, [4]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150342_aux

theorem PEqualNP.Outside.L_meta_150342 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361930455962211797 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_150342_aux.C0, PEqualNP.Outside.L_meta_150342_aux.fan, by decide, by decide +kernel⟩
