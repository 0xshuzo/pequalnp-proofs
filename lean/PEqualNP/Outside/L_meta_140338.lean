import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140338_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140338_aux

theorem PEqualNP.Outside.L_meta_140338 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442504361166827520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_140338_aux.C0, PEqualNP.Outside.L_meta_140338_aux.fan, by decide, by decide +kernel⟩
