import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169811_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169811_aux

theorem PEqualNP.Outside.L_meta_169811 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (144693591355297294 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_169811_aux.C0, PEqualNP.Outside.L_meta_169811_aux.fan, by decide, by decide +kernel⟩
