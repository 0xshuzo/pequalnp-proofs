import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157042_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [9, 1]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 3]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157042_aux

theorem PEqualNP.Outside.L_meta_157042 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18410715276682199039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157042_aux.C0, PEqualNP.Outside.L_meta_157042_aux.fan, by decide, by decide +kernel⟩
