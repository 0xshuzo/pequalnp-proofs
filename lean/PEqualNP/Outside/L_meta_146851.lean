import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146851_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146851_aux

theorem PEqualNP.Outside.L_meta_146851 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18360329937015860940 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146851_aux.C0, PEqualNP.Outside.L_meta_146851_aux.fan, by decide, by decide +kernel⟩
