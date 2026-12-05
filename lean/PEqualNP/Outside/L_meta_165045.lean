import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165045_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165045_aux

theorem PEqualNP.Outside.L_meta_165045 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72057589757500893 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165045_aux.C0, PEqualNP.Outside.L_meta_165045_aux.fan, by decide, by decide +kernel⟩

