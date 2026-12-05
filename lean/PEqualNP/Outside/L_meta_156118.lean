import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156118_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [10, 5]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156118_aux

theorem PEqualNP.Outside.L_meta_156118 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10088217096937799680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_156118_aux.C0, PEqualNP.Outside.L_meta_156118_aux.fan, by decide, by decide +kernel⟩
