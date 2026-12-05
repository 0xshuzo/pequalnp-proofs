import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158679_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [5, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158679_aux

theorem PEqualNP.Outside.L_meta_158679 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432332555758722525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_158679_aux.C0, PEqualNP.Outside.L_meta_158679_aux.fan, by decide, by decide +kernel⟩
