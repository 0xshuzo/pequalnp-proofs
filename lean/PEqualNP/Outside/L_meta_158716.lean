import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158716_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158716_aux

theorem PEqualNP.Outside.L_meta_158716 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432386431827377612 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_158716_aux.C0, PEqualNP.Outside.L_meta_158716_aux.fan, by decide, by decide +kernel⟩
