import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166792_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166792_aux

theorem PEqualNP.Outside.L_meta_166792 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (240664777342780279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_166792_aux.C0, PEqualNP.Outside.L_meta_166792_aux.fan, by decide, by decide +kernel⟩
