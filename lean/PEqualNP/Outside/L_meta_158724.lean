import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158724_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158724_aux

theorem PEqualNP.Outside.L_meta_158724 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1230029087118061808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_158724_aux.C0, PEqualNP.Outside.L_meta_158724_aux.fan, by decide, by decide +kernel⟩
