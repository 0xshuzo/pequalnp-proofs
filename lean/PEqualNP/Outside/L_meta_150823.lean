import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150823_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [1]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [7]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150823_aux

theorem PEqualNP.Outside.L_meta_150823 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (537906890180884343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_150823_aux.C0, PEqualNP.Outside.L_meta_150823_aux.fan, by decide, by decide +kernel⟩
