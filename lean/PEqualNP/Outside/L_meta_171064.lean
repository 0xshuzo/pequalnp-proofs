import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171064_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [4, 2]⟩, ⟨.not, [1]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171064_aux

theorem PEqualNP.Outside.L_meta_171064 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744022169943027 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_171064_aux.C0, PEqualNP.Outside.L_meta_171064_aux.fan, by decide, by decide +kernel⟩
