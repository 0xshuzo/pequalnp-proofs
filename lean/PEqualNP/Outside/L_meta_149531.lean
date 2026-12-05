import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149531_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 7]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149531_aux

theorem PEqualNP.Outside.L_meta_149531 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321754712549337760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_149531_aux.C0, PEqualNP.Outside.L_meta_149531_aux.fan, by decide, by decide +kernel⟩
