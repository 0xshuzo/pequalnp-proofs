import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164481_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [3, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 7]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164481_aux

theorem PEqualNP.Outside.L_meta_164481 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6195921729617679868 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_164481_aux.C0, PEqualNP.Outside.L_meta_164481_aux.fan, by decide, by decide +kernel⟩
