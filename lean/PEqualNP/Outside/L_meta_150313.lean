import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150313_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [9, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150313_aux

theorem PEqualNP.Outside.L_meta_150313 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1075813780361768686 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_150313_aux.C0, PEqualNP.Outside.L_meta_150313_aux.fan, by decide, by decide +kernel⟩
