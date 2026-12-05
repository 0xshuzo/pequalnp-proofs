import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167107_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [10, 3]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167107_aux

theorem PEqualNP.Outside.L_meta_167107 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6125175868689000960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_167107_aux.C0, PEqualNP.Outside.L_meta_167107_aux.fan, by decide, by decide +kernel⟩
