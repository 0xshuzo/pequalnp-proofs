import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171294_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.not, [0]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [11, 5]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171294_aux

theorem PEqualNP.Outside.L_meta_171294 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073456848912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171294_aux.C0, PEqualNP.Outside.L_meta_171294_aux.fan, by decide, by decide +kernel⟩
