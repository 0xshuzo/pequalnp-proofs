import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165155_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [2]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 6]⟩, ⟨.and, [12, 8]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165155_aux

theorem PEqualNP.Outside.L_meta_165155 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (864691128657248256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_165155_aux.C0, PEqualNP.Outside.L_meta_165155_aux.fan, by decide, by decide +kernel⟩

