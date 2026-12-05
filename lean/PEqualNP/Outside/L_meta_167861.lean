import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167861_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [5]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [0, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167861_aux

theorem PEqualNP.Outside.L_meta_167861 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382474410687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_167861_aux.C0, PEqualNP.Outside.L_meta_167861_aux.fan, by decide, by decide +kernel⟩
