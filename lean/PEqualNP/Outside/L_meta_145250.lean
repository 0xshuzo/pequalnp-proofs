import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145250_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [3, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145250_aux

theorem PEqualNP.Outside.L_meta_145250 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302908161587150848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_145250_aux.C0, PEqualNP.Outside.L_meta_145250_aux.fan, by decide, by decide +kernel⟩
