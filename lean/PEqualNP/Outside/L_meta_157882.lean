import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157882_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 1]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157882_aux

theorem PEqualNP.Outside.L_meta_157882 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433179188301123278 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_157882_aux.C0, PEqualNP.Outside.L_meta_157882_aux.fan, by decide, by decide +kernel⟩
