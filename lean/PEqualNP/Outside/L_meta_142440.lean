import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142440_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [6, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142440_aux

theorem PEqualNP.Outside.L_meta_142440 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073351654058 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_142440_aux.C0, PEqualNP.Outside.L_meta_142440_aux.fan, by decide, by decide +kernel⟩
