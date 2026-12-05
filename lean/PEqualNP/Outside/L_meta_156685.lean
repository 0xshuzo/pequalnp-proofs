import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156685_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156685_aux

theorem PEqualNP.Outside.L_meta_156685 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17870283319124426751 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_156685_aux.C0, PEqualNP.Outside.L_meta_156685_aux.fan, by decide, by decide +kernel⟩
