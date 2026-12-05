import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156358_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [1]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156358_aux

theorem PEqualNP.Outside.L_meta_156358 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152921501654056959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_156358_aux.C0, PEqualNP.Outside.L_meta_156358_aux.fan, by decide, by decide +kernel⟩
