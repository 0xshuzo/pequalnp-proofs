import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165689_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 2]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [11, 3]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165689_aux

theorem PEqualNP.Outside.L_meta_165689 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743867535392527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165689_aux.C0, PEqualNP.Outside.L_meta_165689_aux.fan, by decide, by decide +kernel⟩

