import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165209_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [11, 0]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165209_aux

theorem PEqualNP.Outside.L_meta_165209 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9847871182320173056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165209_aux.C0, PEqualNP.Outside.L_meta_165209_aux.fan, by decide, by decide +kernel⟩

