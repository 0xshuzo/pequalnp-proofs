import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170969_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 7]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 0]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170969_aux

theorem PEqualNP.Outside.L_meta_170969 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829747629469695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_170969_aux.C0, PEqualNP.Outside.L_meta_170969_aux.fan, by decide, by decide +kernel⟩
