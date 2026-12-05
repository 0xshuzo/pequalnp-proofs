import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165992_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 2]⟩, ⟨.not, [4]⟩, ⟨.and, [11, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165992_aux

theorem PEqualNP.Outside.L_meta_165992 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (268225002664176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_165992_aux.C0, PEqualNP.Outside.L_meta_165992_aux.fan, by decide, by decide +kernel⟩

