import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166406_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [0]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [8, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166406_aux

theorem PEqualNP.Outside.L_meta_166406 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148614451547358272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_166406_aux.C0, PEqualNP.Outside.L_meta_166406_aux.fan, by decide, by decide +kernel⟩
