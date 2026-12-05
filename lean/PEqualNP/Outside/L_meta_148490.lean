import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148490_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148490_aux

theorem PEqualNP.Outside.L_meta_148490 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (364515656823603210 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148490_aux.C0, PEqualNP.Outside.L_meta_148490_aux.fan, by decide, by decide +kernel⟩
