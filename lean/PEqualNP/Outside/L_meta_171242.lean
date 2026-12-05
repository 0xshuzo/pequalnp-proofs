import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171242_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171242_aux

theorem PEqualNP.Outside.L_meta_171242 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297791270364839936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171242_aux.C0, PEqualNP.Outside.L_meta_171242_aux.fan, by decide, by decide +kernel⟩
