import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147945_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147945_aux

theorem PEqualNP.Outside.L_meta_147945 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592840638239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_147945_aux.C0, PEqualNP.Outside.L_meta_147945_aux.fan, by decide, by decide +kernel⟩
