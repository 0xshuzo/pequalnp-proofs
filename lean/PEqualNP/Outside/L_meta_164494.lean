import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164494_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 1]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164494_aux

theorem PEqualNP.Outside.L_meta_164494 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974415777481805774 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_164494_aux.C0, PEqualNP.Outside.L_meta_164494_aux.fan, by decide, by decide +kernel⟩
