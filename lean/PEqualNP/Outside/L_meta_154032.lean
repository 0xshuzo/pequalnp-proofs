import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154032_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [4]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [10, 0]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154032_aux

theorem PEqualNP.Outside.L_meta_154032 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (187647121195136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_154032_aux.C0, PEqualNP.Outside.L_meta_154032_aux.fan, by decide, by decide +kernel⟩
