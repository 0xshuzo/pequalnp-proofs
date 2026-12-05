import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145083_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.not, [4]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [10, 1]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145083_aux

theorem PEqualNP.Outside.L_meta_145083 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723554386857212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_145083_aux.C0, PEqualNP.Outside.L_meta_145083_aux.fan, by decide, by decide +kernel⟩
