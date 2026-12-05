import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171180_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [0]⟩, ⟨.not, [3]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [8, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171180_aux

theorem PEqualNP.Outside.L_meta_171180 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18014763585896533 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171180_aux.C0, PEqualNP.Outside.L_meta_171180_aux.fan, by decide, by decide +kernel⟩
