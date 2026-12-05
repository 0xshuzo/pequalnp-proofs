import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155861_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 3]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155861_aux

theorem PEqualNP.Outside.L_meta_155861 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859419090943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_155861_aux.C0, PEqualNP.Outside.L_meta_155861_aux.fan, by decide, by decide +kernel⟩
