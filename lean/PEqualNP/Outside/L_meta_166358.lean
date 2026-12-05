import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166358_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166358_aux

theorem PEqualNP.Outside.L_meta_166358 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365863262192660640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_166358_aux.C0, PEqualNP.Outside.L_meta_166358_aux.fan, by decide, by decide +kernel⟩
