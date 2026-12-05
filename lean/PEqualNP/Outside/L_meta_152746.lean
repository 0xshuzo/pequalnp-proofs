import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152746_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152746_aux

theorem PEqualNP.Outside.L_meta_152746 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (49259216152494335 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_152746_aux.C0, PEqualNP.Outside.L_meta_152746_aux.fan, by decide, by decide +kernel⟩
