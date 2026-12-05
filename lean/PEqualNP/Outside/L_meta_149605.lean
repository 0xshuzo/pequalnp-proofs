import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149605_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 5]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149605_aux

theorem PEqualNP.Outside.L_meta_149605 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17197819810835070976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_149605_aux.C0, PEqualNP.Outside.L_meta_149605_aux.fan, by decide, by decide +kernel⟩
