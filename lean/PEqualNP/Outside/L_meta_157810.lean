import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157810_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.not, [3]⟩, ⟨.or, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157810_aux

theorem PEqualNP.Outside.L_meta_157810 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297848147185107131 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157810_aux.C0, PEqualNP.Outside.L_meta_157810_aux.fan, by decide, by decide +kernel⟩
