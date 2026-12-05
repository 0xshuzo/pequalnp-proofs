import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156458_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [12, 7]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156458_aux

theorem PEqualNP.Outside.L_meta_156458 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216960843404463104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_156458_aux.C0, PEqualNP.Outside.L_meta_156458_aux.fan, by decide, by decide +kernel⟩
