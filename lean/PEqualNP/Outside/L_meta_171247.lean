import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171247_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171247_aux

theorem PEqualNP.Outside.L_meta_171247 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250356146866618882 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_171247_aux.C0, PEqualNP.Outside.L_meta_171247_aux.fan, by decide, by decide +kernel⟩
