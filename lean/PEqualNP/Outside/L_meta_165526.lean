import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165526_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [2]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [12, 5]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165526_aux

theorem PEqualNP.Outside.L_meta_165526 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14901863670307880960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_165526_aux.C0, PEqualNP.Outside.L_meta_165526_aux.fan, by decide, by decide +kernel⟩
