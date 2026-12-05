import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165285_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165285_aux

theorem PEqualNP.Outside.L_meta_165285 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361588497063903232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_165285_aux.C0, PEqualNP.Outside.L_meta_165285_aux.fan, by decide, by decide +kernel⟩
