import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149664_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149664_aux

theorem PEqualNP.Outside.L_meta_149664 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216945682169917166 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_149664_aux.C0, PEqualNP.Outside.L_meta_149664_aux.fan, by decide, by decide +kernel⟩
