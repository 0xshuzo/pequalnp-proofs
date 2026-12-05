import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147680_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147680_aux

theorem PEqualNP.Outside.L_meta_147680 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13907046379029184746 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_147680_aux.C0, PEqualNP.Outside.L_meta_147680_aux.fan, by decide, by decide +kernel⟩
