import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159027_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159027_aux

theorem PEqualNP.Outside.L_meta_159027 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574427654142796707 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_159027_aux.C0, PEqualNP.Outside.L_meta_159027_aux.fan, by decide, by decide +kernel⟩

