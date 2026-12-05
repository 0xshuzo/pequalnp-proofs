import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164482_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 7]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164482_aux

theorem PEqualNP.Outside.L_meta_164482 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1431699404 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164482_aux.C0, PEqualNP.Outside.L_meta_164482_aux.fan, by decide, by decide +kernel⟩
