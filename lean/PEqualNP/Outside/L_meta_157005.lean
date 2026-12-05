import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157005_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157005_aux

theorem PEqualNP.Outside.L_meta_157005 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073658992640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157005_aux.C0, PEqualNP.Outside.L_meta_157005_aux.fan, by decide, by decide +kernel⟩
