import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165582_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [4, 11]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165582_aux

theorem PEqualNP.Outside.L_meta_165582 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (270582939699 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_165582_aux.C0, PEqualNP.Outside.L_meta_165582_aux.fan, by decide, by decide +kernel⟩
