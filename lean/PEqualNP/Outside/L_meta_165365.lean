import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165365_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165365_aux

theorem PEqualNP.Outside.L_meta_165365 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (215890199085776638 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165365_aux.C0, PEqualNP.Outside.L_meta_165365_aux.fan, by decide, by decide +kernel⟩
