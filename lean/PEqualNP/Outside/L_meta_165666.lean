import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165666_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.not, [0]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [8, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165666_aux

theorem PEqualNP.Outside.L_meta_165666 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (940422247467659055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165666_aux.C0, PEqualNP.Outside.L_meta_165666_aux.fan, by decide, by decide +kernel⟩

