import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151753_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151753_aux

theorem PEqualNP.Outside.L_meta_151753 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18293056391373389823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_151753_aux.C0, PEqualNP.Outside.L_meta_151753_aux.fan, by decide, by decide +kernel⟩
