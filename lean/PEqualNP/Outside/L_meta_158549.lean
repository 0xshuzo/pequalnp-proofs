import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158549_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158549_aux

theorem PEqualNP.Outside.L_meta_158549 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080863914862903295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_158549_aux.C0, PEqualNP.Outside.L_meta_158549_aux.fan, by decide, by decide +kernel⟩

