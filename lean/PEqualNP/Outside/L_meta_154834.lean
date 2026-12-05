import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154834_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154834_aux

theorem PEqualNP.Outside.L_meta_154834 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17185998415570464384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_154834_aux.C0, PEqualNP.Outside.L_meta_154834_aux.fan, by decide, by decide +kernel⟩
