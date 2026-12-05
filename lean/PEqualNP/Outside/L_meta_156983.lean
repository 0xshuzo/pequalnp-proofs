import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156983_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [11, 3]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156983_aux

theorem PEqualNP.Outside.L_meta_156983 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398892232439824128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_156983_aux.C0, PEqualNP.Outside.L_meta_156983_aux.fan, by decide, by decide +kernel⟩
