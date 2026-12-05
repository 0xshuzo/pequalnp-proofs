import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148496_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148496_aux

theorem PEqualNP.Outside.L_meta_148496 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17188250248603544200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148496_aux.C0, PEqualNP.Outside.L_meta_148496_aux.fan, by decide, by decide +kernel⟩
