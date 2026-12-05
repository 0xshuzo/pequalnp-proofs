import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146215_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146215_aux

theorem PEqualNP.Outside.L_meta_146215 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574428059419279455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_146215_aux.C0, PEqualNP.Outside.L_meta_146215_aux.fan, by decide, by decide +kernel⟩
