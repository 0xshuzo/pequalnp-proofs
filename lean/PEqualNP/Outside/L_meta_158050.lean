import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158050_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158050_aux

theorem PEqualNP.Outside.L_meta_158050 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (632765406100637896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_158050_aux.C0, PEqualNP.Outside.L_meta_158050_aux.fan, by decide, by decide +kernel⟩
