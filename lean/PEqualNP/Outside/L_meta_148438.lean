import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148438_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [12, 1]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148438_aux

theorem PEqualNP.Outside.L_meta_148438 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14177406396986818560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_148438_aux.C0, PEqualNP.Outside.L_meta_148438_aux.fan, by decide, by decide +kernel⟩
