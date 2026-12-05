import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147679_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 3]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147679_aux

theorem PEqualNP.Outside.L_meta_147679 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1081056325355482880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_147679_aux.C0, PEqualNP.Outside.L_meta_147679_aux.fan, by decide, by decide +kernel⟩
