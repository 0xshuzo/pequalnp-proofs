import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157065_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 1]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157065_aux

theorem PEqualNP.Outside.L_meta_157065 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2449995581543887667 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_157065_aux.C0, PEqualNP.Outside.L_meta_157065_aux.fan, by decide, by decide +kernel⟩
