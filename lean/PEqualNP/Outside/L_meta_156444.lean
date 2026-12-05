import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156444_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 1]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156444_aux

theorem PEqualNP.Outside.L_meta_156444 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15982393122609749469 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_156444_aux.C0, PEqualNP.Outside.L_meta_156444_aux.fan, by decide, by decide +kernel⟩
