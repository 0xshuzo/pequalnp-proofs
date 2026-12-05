import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143012_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143012_aux

theorem PEqualNP.Outside.L_meta_143012 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9944099710006462976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_143012_aux.C0, PEqualNP.Outside.L_meta_143012_aux.fan, by decide, by decide +kernel⟩
