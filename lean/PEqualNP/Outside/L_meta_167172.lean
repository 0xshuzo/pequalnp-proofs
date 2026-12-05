import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167172_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [4]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167172_aux

theorem PEqualNP.Outside.L_meta_167172 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374911660243602636 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_167172_aux.C0, PEqualNP.Outside.L_meta_167172_aux.fan, by decide, by decide +kernel⟩
