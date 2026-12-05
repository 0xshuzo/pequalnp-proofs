import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158695_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158695_aux

theorem PEqualNP.Outside.L_meta_158695 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (46909632817834 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_158695_aux.C0, PEqualNP.Outside.L_meta_158695_aux.fan, by decide, by decide +kernel⟩
