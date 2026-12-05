import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165978_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [8, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165978_aux

theorem PEqualNP.Outside.L_meta_165978 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207128280268800000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165978_aux.C0, PEqualNP.Outside.L_meta_165978_aux.fan, by decide, by decide +kernel⟩
