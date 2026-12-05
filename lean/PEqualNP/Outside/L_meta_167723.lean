import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167723_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167723_aux

theorem PEqualNP.Outside.L_meta_167723 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216886076580036608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_167723_aux.C0, PEqualNP.Outside.L_meta_167723_aux.fan, by decide, by decide +kernel⟩
