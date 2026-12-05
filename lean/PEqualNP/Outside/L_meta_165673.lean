import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165673_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165673_aux

theorem PEqualNP.Outside.L_meta_165673 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872316014290272000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165673_aux.C0, PEqualNP.Outside.L_meta_165673_aux.fan, by decide, by decide +kernel⟩

