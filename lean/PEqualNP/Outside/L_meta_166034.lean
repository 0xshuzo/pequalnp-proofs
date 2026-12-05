import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166034_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [4]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166034_aux

theorem PEqualNP.Outside.L_meta_166034 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889147613921421866 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_166034_aux.C0, PEqualNP.Outside.L_meta_166034_aux.fan, by decide, by decide +kernel⟩
