import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149612_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 0]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149612_aux

theorem PEqualNP.Outside.L_meta_149612 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5788626720962991445 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_149612_aux.C0, PEqualNP.Outside.L_meta_149612_aux.fan, by decide, by decide +kernel⟩
