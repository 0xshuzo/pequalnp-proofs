import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146926_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [2, 10]⟩, ⟨.and, [11, 8]⟩, ⟨.and, [12, 8]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146926_aux

theorem PEqualNP.Outside.L_meta_146926 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17307544478247075840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_146926_aux.C0, PEqualNP.Outside.L_meta_146926_aux.fan, by decide, by decide +kernel⟩
