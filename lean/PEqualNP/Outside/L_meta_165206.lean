import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165206_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165206_aux

theorem PEqualNP.Outside.L_meta_165206 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389040819646641970 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165206_aux.C0, PEqualNP.Outside.L_meta_165206_aux.fan, by decide, by decide +kernel⟩

