import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159041_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [4, 11]⟩, ⟨.and, [12, 0]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159041_aux

theorem PEqualNP.Outside.L_meta_159041 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297651115560405128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_159041_aux.C0, PEqualNP.Outside.L_meta_159041_aux.fan, by decide, by decide +kernel⟩
