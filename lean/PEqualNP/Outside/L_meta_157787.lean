import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157787_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [2, 10]⟩, ⟨.not, [9]⟩, ⟨.or, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157787_aux

theorem PEqualNP.Outside.L_meta_157787 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67555055283208439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_157787_aux.C0, PEqualNP.Outside.L_meta_157787_aux.fan, by decide, by decide +kernel⟩
