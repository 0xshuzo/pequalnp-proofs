import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149881_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149881_aux

theorem PEqualNP.Outside.L_meta_149881 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373274711019420672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_149881_aux.C0, PEqualNP.Outside.L_meta_149881_aux.fan, by decide, by decide +kernel⟩
