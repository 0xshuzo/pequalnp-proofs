import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143114_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 5]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143114_aux

theorem PEqualNP.Outside.L_meta_143114 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073658236144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_143114_aux.C0, PEqualNP.Outside.L_meta_143114_aux.fan, by decide, by decide +kernel⟩
