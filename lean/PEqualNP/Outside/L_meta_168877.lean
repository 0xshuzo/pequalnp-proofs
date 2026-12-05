import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168877_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [8, 11]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168877_aux

theorem PEqualNP.Outside.L_meta_168877 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659530591608242175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_168877_aux.C0, PEqualNP.Outside.L_meta_168877_aux.fan, by decide, by decide +kernel⟩
