import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170013_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.not, [4]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [11, 0]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170013_aux

theorem PEqualNP.Outside.L_meta_170013 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818334269177770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_170013_aux.C0, PEqualNP.Outside.L_meta_170013_aux.fan, by decide, by decide +kernel⟩
