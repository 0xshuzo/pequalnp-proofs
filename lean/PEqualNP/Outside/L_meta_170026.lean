import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170026_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170026_aux

theorem PEqualNP.Outside.L_meta_170026 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727516324233216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_170026_aux.C0, PEqualNP.Outside.L_meta_170026_aux.fan, by decide, by decide +kernel⟩
