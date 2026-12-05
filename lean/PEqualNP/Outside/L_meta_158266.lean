import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158266_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158266_aux

theorem PEqualNP.Outside.L_meta_158266 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (562958543355904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_158266_aux.C0, PEqualNP.Outside.L_meta_158266_aux.fan, by decide, by decide +kernel⟩
