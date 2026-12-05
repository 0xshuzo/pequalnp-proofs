import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165691_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [7, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165691_aux

theorem PEqualNP.Outside.L_meta_165691 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2408091528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165691_aux.C0, PEqualNP.Outside.L_meta_165691_aux.fan, by decide, by decide +kernel⟩

