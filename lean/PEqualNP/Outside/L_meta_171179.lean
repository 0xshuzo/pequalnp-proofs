import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171179_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171179_aux

theorem PEqualNP.Outside.L_meta_171179 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (201329676 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171179_aux.C0, PEqualNP.Outside.L_meta_171179_aux.fan, by decide, by decide +kernel⟩
