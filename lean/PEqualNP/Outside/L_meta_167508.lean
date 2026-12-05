import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167508_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167508_aux

theorem PEqualNP.Outside.L_meta_167508 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388699573474645 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_167508_aux.C0, PEqualNP.Outside.L_meta_167508_aux.fan, by decide, by decide +kernel⟩
