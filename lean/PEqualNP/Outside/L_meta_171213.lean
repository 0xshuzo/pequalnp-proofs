import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171213_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [2]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [11, 1]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171213_aux

theorem PEqualNP.Outside.L_meta_171213 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395271852543180 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171213_aux.C0, PEqualNP.Outside.L_meta_171213_aux.fan, by decide, by decide +kernel⟩
