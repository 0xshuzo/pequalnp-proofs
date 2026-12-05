import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166945_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166945_aux

theorem PEqualNP.Outside.L_meta_166945 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659529559468609295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_166945_aux.C0, PEqualNP.Outside.L_meta_166945_aux.fan, by decide, by decide +kernel⟩
