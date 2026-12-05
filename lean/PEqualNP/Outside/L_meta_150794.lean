import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150794_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [10, 5]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150794_aux

theorem PEqualNP.Outside.L_meta_150794 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073692794880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_150794_aux.C0, PEqualNP.Outside.L_meta_150794_aux.fan, by decide, by decide +kernel⟩
