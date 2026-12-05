import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148855_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.not, [0]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148855_aux

theorem PEqualNP.Outside.L_meta_148855 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216769073114660928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_148855_aux.C0, PEqualNP.Outside.L_meta_148855_aux.fan, by decide, by decide +kernel⟩
