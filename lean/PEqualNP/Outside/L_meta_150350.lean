import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150350_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [5, 0]⟩, ⟨.not, [3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 2]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150350_aux

theorem PEqualNP.Outside.L_meta_150350 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365863670214553854 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_150350_aux.C0, PEqualNP.Outside.L_meta_150350_aux.fan, by decide, by decide +kernel⟩
