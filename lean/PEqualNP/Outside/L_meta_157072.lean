import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157072_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [11, 4]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157072_aux

theorem PEqualNP.Outside.L_meta_157072 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18224941796302782464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157072_aux.C0, PEqualNP.Outside.L_meta_157072_aux.fan, by decide, by decide +kernel⟩
