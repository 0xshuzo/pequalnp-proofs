import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166486_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [9, 6]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166486_aux

theorem PEqualNP.Outside.L_meta_166486 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (19 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_166486_aux.C0, PEqualNP.Outside.L_meta_166486_aux.fan, by decide, by decide +kernel⟩
