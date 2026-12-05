import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165655_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 9]⟩, ⟨.or, [12, 2]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165655_aux

theorem PEqualNP.Outside.L_meta_165655 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302065935444475903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_165655_aux.C0, PEqualNP.Outside.L_meta_165655_aux.fan, by decide, by decide +kernel⟩

