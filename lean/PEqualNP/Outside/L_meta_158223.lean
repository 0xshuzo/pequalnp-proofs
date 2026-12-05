import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158223_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [4]⟩, ⟨.and, [2, 8]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158223_aux

theorem PEqualNP.Outside.L_meta_158223 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746981695832719359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_158223_aux.C0, PEqualNP.Outside.L_meta_158223_aux.fan, by decide, by decide +kernel⟩
