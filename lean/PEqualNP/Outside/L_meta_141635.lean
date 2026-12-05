import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141635_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [9, 7]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141635_aux

theorem PEqualNP.Outside.L_meta_141635 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17938111029669066992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_141635_aux.C0, PEqualNP.Outside.L_meta_141635_aux.fan, by decide, by decide +kernel⟩
