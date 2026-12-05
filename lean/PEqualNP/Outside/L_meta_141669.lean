import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141669_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 6]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141669_aux

theorem PEqualNP.Outside.L_meta_141669 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977907708297045 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_141669_aux.C0, PEqualNP.Outside.L_meta_141669_aux.fan, by decide, by decide +kernel⟩
