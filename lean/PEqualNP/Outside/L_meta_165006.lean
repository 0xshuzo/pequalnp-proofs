import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165006_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165006_aux

theorem PEqualNP.Outside.L_meta_165006 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216958789264777216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165006_aux.C0, PEqualNP.Outside.L_meta_165006_aux.fan, by decide, by decide +kernel⟩

