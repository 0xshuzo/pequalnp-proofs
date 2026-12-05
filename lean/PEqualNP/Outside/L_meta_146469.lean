import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146469_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 0]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146469_aux

theorem PEqualNP.Outside.L_meta_146469 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2862653600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146469_aux.C0, PEqualNP.Outside.L_meta_146469_aux.fan, by decide, by decide +kernel⟩
