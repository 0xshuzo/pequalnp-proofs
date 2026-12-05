import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156279_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156279_aux

theorem PEqualNP.Outside.L_meta_156279 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18376374255774727957 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_156279_aux.C0, PEqualNP.Outside.L_meta_156279_aux.fan, by decide, by decide +kernel⟩
