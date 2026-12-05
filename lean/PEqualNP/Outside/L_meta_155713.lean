import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155713_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155713_aux

theorem PEqualNP.Outside.L_meta_155713 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229970585368474419 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_155713_aux.C0, PEqualNP.Outside.L_meta_155713_aux.fan, by decide, by decide +kernel⟩
