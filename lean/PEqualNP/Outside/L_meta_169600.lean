import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169600_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [8, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169600_aux

theorem PEqualNP.Outside.L_meta_169600 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470715490030 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_169600_aux.C0, PEqualNP.Outside.L_meta_169600_aux.fan, by decide, by decide +kernel⟩
