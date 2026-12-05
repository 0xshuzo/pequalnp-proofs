import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156580_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [3]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [11, 5]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156580_aux

theorem PEqualNP.Outside.L_meta_156580 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073424325836 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_156580_aux.C0, PEqualNP.Outside.L_meta_156580_aux.fan, by decide, by decide +kernel⟩
