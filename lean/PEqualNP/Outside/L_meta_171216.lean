import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171216_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171216_aux

theorem PEqualNP.Outside.L_meta_171216 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18429010879577128959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_171216_aux.C0, PEqualNP.Outside.L_meta_171216_aux.fan, by decide, by decide +kernel⟩
