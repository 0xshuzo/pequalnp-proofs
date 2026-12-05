import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156447_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [7]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156447_aux

theorem PEqualNP.Outside.L_meta_156447 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829380468768767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_156447_aux.C0, PEqualNP.Outside.L_meta_156447_aux.fan, by decide, by decide +kernel⟩
