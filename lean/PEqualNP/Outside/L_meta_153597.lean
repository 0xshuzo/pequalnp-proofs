import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153597_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [9]⟩, ⟨.not, [5]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [11, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153597_aux

theorem PEqualNP.Outside.L_meta_153597 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (983052 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_153597_aux.C0, PEqualNP.Outside.L_meta_153597_aux.fan, by decide, by decide +kernel⟩
