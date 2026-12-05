import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169047_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169047_aux

theorem PEqualNP.Outside.L_meta_169047 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5519036319031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_169047_aux.C0, PEqualNP.Outside.L_meta_169047_aux.fan, by decide, by decide +kernel⟩
