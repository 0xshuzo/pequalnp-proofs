import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154727_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [11, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154727_aux

theorem PEqualNP.Outside.L_meta_154727 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1013009672174567424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_154727_aux.C0, PEqualNP.Outside.L_meta_154727_aux.fan, by decide, by decide +kernel⟩
