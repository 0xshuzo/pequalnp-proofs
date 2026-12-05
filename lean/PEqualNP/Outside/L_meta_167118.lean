import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167118_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [2, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 6]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167118_aux

theorem PEqualNP.Outside.L_meta_167118 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226345803951177200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_167118_aux.C0, PEqualNP.Outside.L_meta_167118_aux.fan, by decide, by decide +kernel⟩
