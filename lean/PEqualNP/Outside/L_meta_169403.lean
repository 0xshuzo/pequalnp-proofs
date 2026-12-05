import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169403_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [12, 9]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169403_aux

theorem PEqualNP.Outside.L_meta_169403 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838207209551429632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_169403_aux.C0, PEqualNP.Outside.L_meta_169403_aux.fan, by decide, by decide +kernel⟩
