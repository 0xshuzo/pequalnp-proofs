import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149153_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [9, 1]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149153_aux

theorem PEqualNP.Outside.L_meta_149153 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974414673624747212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_149153_aux.C0, PEqualNP.Outside.L_meta_149153_aux.fan, by decide, by decide +kernel⟩
