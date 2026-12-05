import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149464_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 5]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149464_aux

theorem PEqualNP.Outside.L_meta_149464 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744071327216128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_149464_aux.C0, PEqualNP.Outside.L_meta_149464_aux.fan, by decide, by decide +kernel⟩
