import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147972_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 4]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147972_aux

theorem PEqualNP.Outside.L_meta_147972 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603012014080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_147972_aux.C0, PEqualNP.Outside.L_meta_147972_aux.fan, by decide, by decide +kernel⟩
