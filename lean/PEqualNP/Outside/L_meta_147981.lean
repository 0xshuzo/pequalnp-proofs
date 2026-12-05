import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147981_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147981_aux

theorem PEqualNP.Outside.L_meta_147981 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592840630272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_147981_aux.C0, PEqualNP.Outside.L_meta_147981_aux.fan, by decide, by decide +kernel⟩
