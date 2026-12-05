import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165995_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165995_aux

theorem PEqualNP.Outside.L_meta_165995 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (732996610560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165995_aux.C0, PEqualNP.Outside.L_meta_165995_aux.fan, by decide, by decide +kernel⟩

