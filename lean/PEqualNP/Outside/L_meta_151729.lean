import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151729_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [2]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151729_aux

theorem PEqualNP.Outside.L_meta_151729 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12682048244805513135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_151729_aux.C0, PEqualNP.Outside.L_meta_151729_aux.fan, by decide, by decide +kernel⟩
