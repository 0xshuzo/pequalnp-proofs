import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157059_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157059_aux

theorem PEqualNP.Outside.L_meta_157059 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361553176610775040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157059_aux.C0, PEqualNP.Outside.L_meta_157059_aux.fan, by decide, by decide +kernel⟩
