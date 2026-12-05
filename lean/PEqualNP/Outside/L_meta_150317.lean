import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150317_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150317_aux

theorem PEqualNP.Outside.L_meta_150317 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216960988288035328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_150317_aux.C0, PEqualNP.Outside.L_meta_150317_aux.fan, by decide, by decide +kernel⟩
